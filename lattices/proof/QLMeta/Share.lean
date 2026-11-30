/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public meta import QLMeta.Run
public meta import QLMeta.Terms
public meta import Lean.Elab.Tactic.ElabTerm
public meta import Lean.Elab.BuiltinTerm
public meta import Lean.Util.CollectFVars

/-! # Proof terms name what they repeat

A term that stands below different numbers of binders is stored once for each number, since its variables are indices.
`share` names such terms by `let`, directly below the binder of their last variable. Every outermost tactic block that
proves a proposition passes its result through `share`; `unshare` puts the values back. The kernel checks the result. -/

public meta section

namespace QL.Share

open Lean Meta

/-- The parts of a term. -/
def partsOf : Expr → Array Expr
  | .app f a => #[f, a]
  | .lam _ t b _ | .forallE _ t b _ => #[t, b]
  | .letE _ t v b _ => #[t, v, b]
  | .mdata _ b | .proj _ _ b => #[b]
  | _ => #[]

/-- The term with other parts. -/
def withParts : Expr → Array Expr → Expr
  | .app .., #[f, a] => .app f a
  | .lam n _ _ i, #[t, b] => .lam n t b i
  | .forallE n _ _ i, #[t, b] => .forallE n t b i
  | .letE n _ _ _ nd, #[t, v, b] => .letE n t v b nd
  | .mdata d _, #[b] => .mdata d b
  | .proj s k _, #[b] => .proj s k b
  | e, _ => e

/-- Whether `e` begins with a binder. -/
def binds (e : Expr) : Bool := e.isBinding || e.isLet

/-- Whether the part number `k` of `e` stands below the binder of `e`. -/
def isBody (e : Expr) (k : Nat) : Bool := binds e && k == if e.isLet then 2 else 1

/-- A subterm at a place: the term, the places of the binders around it (innermost first), the place of the binder of
its last variable, the places of its parts, and a hash in which a variable counts by its `height`. -/
structure Place where
  term : Expr
  binders : List Nat
  owner : Option Nat
  parts : Array Nat := #[]
  code : UInt64 := 0
  /-- for a binder: one more than the height of its last variable; it does not depend on the binders in between -/
  height : Nat := 0
  deriving Inhabited

/-- The places, and for each the first place at which the same term stands. Terms are told apart by their hashes; a
collision would give a proof that the kernel rejects (`accepted`). -/
structure Graph where
  loose : Std.HashMap ExprStructEq Nat := {}
  seen : Std.HashMap (ExprStructEq × Option Nat) Nat := {}
  places : Array Place := #[]
  firstOf : Std.HashMap (UInt64 × Option Nat) Nat := {}
  first : Array Nat := #[]
  /-- the place of the type of a term; the place itself if it has no usable type -/
  types : Std.HashMap Nat Nat := {}
  context : LocalContext
  /-- the stem of the names of variables -/
  stem : Name

abbrev M := StateRefT Graph MetaM

/-- The loose indices of `e`, as the bits of a number. -/
partial def loose (e : Expr) : M Nat := do
  unless e.hasLooseBVars do return 0
  if let .bvar i := e then return 1 <<< i
  if let some m := (← get).loose[ExprStructEq.mk e]? then return m
  let m ← (partsOf e).zipIdx.foldlM (init := 0) fun m (x, k) => return m ||| (← loose x) >>> (isBody e k).toNat
  modify fun g => { g with loose := g.loose.insert ⟨e⟩ m }
  return m

/-- Whether `e` has a variable. Other terms are the same below all binders. -/
def hasVariable (e : Expr) : Bool := e.hasLooseBVars || e.hasFVar

/-- The place of `e` below the `binders`. -/
partial def visit (binders : List Nat) (e : Expr) : M Nat := do
  let m ← loose e
  let owner := if m == 0 then none else binders[(m ^^^ (m - 1)).log2]?
  if let some i := (← get).seen[(ExprStructEq.mk e, owner)]? then return i
  let height := (owner.map ((← get).places[·]!.height)).getD 0
  let i ← modifyGet fun g => (g.places.size,
    { g with places := g.places.push { term := e, binders, owner, height := height + 1 }
             seen := g.seen.insert (⟨e⟩, owner) g.places.size })
  let tag := match e with
    | .bvar _ => mixHash 1 (hash height)
    | .app .. => 2
    | .lam n _ _ bi => hash (3, height, n, bi)
    | .forallE n _ _ bi => hash (4, height, n, bi)
    | .letE n _ _ _ nd => hash (5, height, n, nd)
    | .proj s k _ => hash (6, s, k)
    | .mdata d _ => hash (7, toString d)
    | _ => 0
  let parts ← (partsOf e).mapIdxM fun k x => visit (if isBody e k then i :: binders else binders) x
  modify fun g =>
    let code := if m == 0 then mixHash 0 (hash i) else parts.foldl (fun h p => mixHash h g.places[p]!.code) tag
    let plain := !hasVariable e && !binds e && parts.all (g.places[·]!.parts.isEmpty)
    { g with places := g.places.modify i ({ · with parts := if plain then #[] else parts, code }) }
  return i

/-- `visit`, with the result and the new places reduced to first places. -/
def enter (binders : List Nat) (e : Expr) : M Nat := do
  let i ← visit binders (ShareCommon.shareCommon' e)
  for j in [(← get).first.size:(← get).places.size] do
    modify fun g =>
      let p := g.places[j]!
      let key := (p.code, p.owner.map (g.first[·]!))
      let (old, firstOf) := g.firstOf.getThenInsertIfNew? key j
      { g with firstOf, first := g.first.push (old.getD j) }
  return (← get).first[i]!

/-- The variable of the binder at a place. -/
def variableAt (g : Graph) (i : Nat) : FVarId := ⟨.num g.stem g.first[i]!⟩

/-- The part `e` of a term below the `binders`, with declared variables for its indices. -/
partial def declared (binders : List Nat) (e : Expr) : M Expr := do
  let m ← loose e
  let mut xs := #[]
  for b in binders.take e.looseBVarRange, k in [0:e.looseBVarRange] do
    let x := variableAt (← get) b
    xs := xs.push (.fvar x)
    if m.testBit k && !(← get).context.contains x then
      let p := (← get).places[b]!
      if let .letE n t v _ nd := p.term then
        let (t, v) := (← declared p.binders t, ← declared p.binders v)
        modify fun g => { g with context := g.context.mkLetDecl x n t v nd }
      else
        let t ← declared p.binders p.term.bindingDomain!
        modify fun g => { g with context := g.context.mkLocalDecl x p.term.bindingName! t }
  return e.instantiate xs

/-- Finds the type of the term at the place `i`. -/
def addType (i : Nat) : M Unit := do
  let p := (← get).places[i]!
  let e ← declared p.binders p.term
  let g ← get
  let type ← attempt? (withLCtx g.context {} (inferType e) : MetaM _)
  let xs := p.binders.reverse.toArray.map fun b => .fvar (variableAt g b)
  let j ← match type with
    | some t => if p.term.isApp && t.isForall then pure i else enter p.binders (t.headBeta.abstract xs)
    | none => pure i
  modify fun g => { g with types := g.types.insert i j }

/-- The first places below `i`, each after its parts and its type. -/
partial def order (g : Graph) (i : Nat) : StateM (Array Bool × Array Nat) Unit := do
  if (← get).1[i]! then return
  modify fun (seen, out) => (seen.set! i true, out)
  for p in g.places[i]!.parts do order g g.first[p]!
  if let some t := g.types[i]? then order g t
  modify fun (seen, out) => (seen, out.push i)

/-- The least number of nodes with variables in a term that gets a name. -/
def least : Nat := 3

/-- Where a term stands. A region is what lies below the same binders. -/
inductive Region where
  | nowhere | several | root
  /-- in the term at a place, which is closed or gets a name -/
  | term (i : Nat)
  /-- in the body of the binder at a place -/
  | body (i : Nat)
  deriving BEq, Inhabited

/-- The places that get a name, in an order in which they can be defined: the large terms that stand in two regions.
With `typed` only terms whose type is known are taken. -/
def choose (g : Graph) (root : Nat) (typed : Bool) : Array Nat := Id.run do
  let all := ((order g root).run (.replicate g.places.size false, #[])).2.2
  let mut size := Array.replicate g.places.size 0
  for i in all do
    let parts := g.places[i]!.parts
    if hasVariable g.places[i]!.term && !parts.isEmpty then
      size := size.set! i (min least (parts.foldl (fun s p => s + size[g.first[p]!]!) 1))
  let mut region := (Array.replicate g.places.size Region.nowhere).set! root .root
  let mut named := #[]
  let put (region : Array Region) (i : Nat) (r : Region) :=
    region.modify i fun s => if s == .nowhere || s == r then r else .several
  for i in all.reverse do
    let p := g.places[i]!
    let mut r := region[i]!
    if r == .nowhere then continue
    unless hasVariable p.term do r := .term i
    if r == .several && size[i]! ≥ least && (g.types[i]?.elim (!typed) (· != i)) then
      named := named.push i
      r := .term i
      if let some t := g.types[i]? then region := put region t r
    for part in p.parts, k in [0:3] do
      region := put region g.first[part]! (if isBody p.term k && r != .several then .body i else r)
  return named.reverse

/-- The name of the variables that `share` introduces. -/
def mark : Name := `_shared

/-- What is to be written: the places that get a name, by the binder of their last variable. -/
structure Plan where
  graph : Graph
  names : Std.HashMap (Option Nat) (Array Nat)
  named : Array Bool

/-- What is written: the levels of the names and of the variables, by their places, and the terms of the present
region. -/
structure Sheet where
  nameLevel : Array Nat
  variableLevel : Array Nat
  done : Std.HashMap Nat Expr := {}
  closed : Std.HashMap Nat Expr := {}

mutual

/-- The term at the first place `i`, below `depth` binders. -/
partial def write (depth i : Nat) (top := false) : ReaderT Plan (StateM Sheet) Expr := do
  let g := (← read).graph
  let p := g.places[i]!
  if (← read).named[i]! && !top then return .bvar (depth - 1 - (← get).nameLevel[i]!)
  if p.term.isBVar then return .bvar (depth - 1 - (← get).variableLevel[g.first[p.owner.get!]!]!)
  if p.parts.isEmpty then return p.term
  if let some e := (← get).done[i]? <|> (← get).closed[i]? then return e
  let e := withParts p.term <| ← p.parts.mapIdxM fun k part => do
    unless isBody p.term k do return ← write depth g.first[part]!
    modify fun s => { s with variableLevel := s.variableLevel.set! i depth }
    below (depth + 1) (some i) g.first[part]!
  modify fun s =>
    if hasVariable p.term then { s with done := s.done.insert i e } else { s with closed := s.closed.insert i e }
  return e

/-- The term at `i`, after the definitions of the names whose last variable is bound at `owner`. -/
partial def below (depth : Nat) (owner : Option Nat) (i : Nat) : ReaderT Plan (StateM Sheet) Expr := do
  let outer ← modifyGet fun s => (s.done, { s with done := {} })
  let mut definitions := #[]
  for j in (← read).names.getD owner #[] do
    let depth := depth + definitions.size
    definitions := definitions.push (← write depth (← read).graph.types[j]!, ← write depth j true)
    modify fun s => { s with nameLevel := s.nameLevel.set! j depth, done := {} }
  let e ← write (depth + definitions.size) i
  modify fun s => { s with done := outer }
  return definitions.foldr (fun (t, v) e => .letE mark t v e false) e

end

/-- `e`, with names for the terms that it repeats below different binders. -/
def share (e : Expr) : MetaM Expr := do
  StateRefT'.run' (s := ({ context := ← getLCtx, stem := ← mkFreshId } : Graph)) do
    let root ← enter [] e
    -- the types of the chosen terms are terms that may be chosen
    for _ in [0:2] do
      for i in choose (← get) root false do
        unless (← get).types.contains i do addType i
    let graph ← get
    let chosen := choose graph root true
    if chosen.isEmpty then return e
    let names := chosen.foldl (init := {}) fun names i =>
      names.alter (graph.places[i]!.owner.map (graph.first[·]!)) fun l => (l.getD #[]).push i
    let named := chosen.foldl (·.set! · true) (.replicate graph.places.size false)
    let levels := Array.replicate graph.places.size 0
    return ((below 0 none root).run { graph, names, named } |>.run { nameLevel := levels, variableLevel := levels }).1

/-- What an index stands for: a binder that stays, at its level, or the value of a name with its scope. -/
inductive Slot where
  | kept (level : Nat)
  | value (v : Expr) (scope : Nat)
  deriving Inhabited

/-- The scopes met so far, each once, and the terms written for each scope and number of binders. -/
structure Scopes where
  scopes : Array (PersistentArray Slot) := #[{}]
  known : Std.HashMap (Nat × Nat × ExprStructEq) Nat := {}
  done : Std.HashMap (ExprStructEq × Nat × Nat) Expr := {}

/-- `e`, with the values in place of the names that `share` has introduced. A value is written once for each number of
binders below which it stands. -/
partial def unshare (e : Expr) : Expr :=
  if (e.find? named).isSome then ShareCommon.shareCommon' ((go e 0 0).run' {} |>.run) else e
where
  named (e : Expr) : Bool := e.isLet && e.letName! == mark
  enter (scope : Nat) (slot : Slot) : StateM Scopes Nat := do
    let key := match slot with
      | .kept level => (scope, level + 1, ⟨default⟩)
      | .value v _ => (scope, 0, ⟨v⟩)
    if let some i := (← get).known[key]? then return i
    modifyGet fun s => (s.scopes.size,
      { s with scopes := s.scopes.push (s.scopes[scope]!.push slot), known := s.known.insert key s.scopes.size })
  go (e : Expr) (scope depth : Nat) : StateM Scopes Expr := do
    let (scope, depth) := if e.hasLooseBVars then (scope, depth) else (0, 0)
    if let some r := (← get).done[(ExprStructEq.mk e, scope, depth)]? then return r
    let r ← match e with
      | .bvar i =>
        let slots := (← get).scopes[scope]!
        if slots.size ≤ i then pure <| .bvar (i - slots.size + depth) else
          match slots[slots.size - 1 - i]! with
          | .kept level => pure <| .bvar (depth - 1 - level)
          | .value v scope => go v scope depth
      | _ =>
        if named e then go e.letBody! (← enter scope (.value e.letValue! scope)) depth
        else withParts e <$> (partsOf e).mapIdxM fun k x => do
          if isBody e k then go x (← enter scope (.kept depth)) (depth + 1) else go x scope depth
    modify fun s => { s with done := s.done.insert (⟨e⟩, scope, depth) r }
    return r

open Elab Tactic

/-- The number of nodes of `e`, as it is stored below the binders of the variables `xs`. -/
def nodes (xs : Array Expr) (e : Expr) : IO Nat := (ShareCommon.shareCommon' (e.abstract xs)).numObjs

/-- Whether the kernel accepts the proof, for all values of the variables `xs`, within the limits that hold for
declarations. Nothing is declared. -/
def accepted (xs : Array Expr) (type proof : Expr) : MetaM Bool := do
  let names ← getDeclNGen
  let check := withOptions (Elab.async.set · false) do Terms.addThm (← mkAuxDeclName) none xs type proof
  try Option.isSome <$> attempt? (withoutModifyingEnv check)
  finally setDeclNGen names

/-- The option that is set inside an outermost tactic block. -/
def inside : Name := `QL.Share.inside

/-- Runs the tactics; if they prove a proposition, the proof passes through `share`. The names are kept if they save a
tenth of the nodes. -/
syntax "share_terms " Lean.Parser.Tactic.tacticSeq : tactic

elab_rules : tactic | `(tactic| share_terms $tactics) => do
  let goal ← getMainGoal
  unless ← goal.withContext (goal.getType >>= fun T => isProp T) do return ← evalTactic tactics
  withOptions (·.setBool inside true) do
    evalTactic tactics
    Term.synthesizeSyntheticMVars (postpone := .no)
  let proof ← instantiateMVars (.mvar goal)
  let context := (← goal.getDecl).lctx
  -- recursive calls stay in place, for the proof of termination
  unless proof.hasExprMVar || (collectFVars {} proof).fvarIds.any (context.find? · |>.any (·.isAuxDecl)) do
    goal.withContext <| uncharged do
      let shared ← share proof
      let xs := context.foldl (init := #[]) fun xs d => if d.isAuxDecl then xs else xs.push d.toExpr
      if shared != proof && 10 * (← nodes xs shared) ≤ 9 * (← nodes xs proof) then
        -- names can lead the kernel to unfold too much; then the proof stays as it is
        if ← accepted xs (← goal.getType) shared then goal.assign shared

/-- An outermost tactic block runs under `share_terms`. -/
@[term_elab Lean.Parser.Term.byTactic] def elabBy : Term.TermElab := fun stx type? => do
  if (← getOptions).getBool inside then throwUnsupportedSyntax
  Term.elabByTactic (stx.setArg 1 (← withRef stx[0] `(Lean.Parser.Tactic.tacticSeq| share_terms $(⟨stx[1]⟩)))) type?

end QL.Share
