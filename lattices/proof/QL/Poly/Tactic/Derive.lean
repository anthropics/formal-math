/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Tactic.Engine
public meta import QL.Poly.Tactic.Engine
import PaperDefs.Common.Encodings

/-! # `derive_poly` and `@[poly_def]`: the rule of a definition is generated -/

public meta section

namespace QL.PolyTac

open Lean Meta Elab Term Terms

/-- An item after `given` in `derive_poly`. -/
declare_syntax_cat polyGiven (behavior := both)
syntax &"unary " term:max : polyGiven
syntax &"enum " term:max : polyGiven
syntax &"bd " term:max : polyGiven
syntax &"fixed " ident+ : polyGiven
syntax &"each " ident : polyGiven
syntax (priority := high) atomic("(" ident " : ") term ")" : polyGiven
syntax (priority := high) atomic("(" ident " := ") term ")" : polyGiven
syntax "[" term "]" : polyGiven
syntax term : polyGiven

/-- How many fields in a row may stand between an argument and a part that becomes a hypothesis. -/
def fieldDepth : Nat := 5

/-- How often the goals that are left become hypotheses. -/
def assumingRounds : Nat := 3

/-- What is asked of `derive_poly`. -/
structure Request where
  /-- `unary` or `bd` -/
  kind : Option Name := none
  /-- the judgment after `as`, with its arguments -/
  head : Option (Name × Array Term) := none
  /-- the items after `given` -/
  given : Array Syntax := #[]
  /-- the list that is handed to `poly` -/
  items : Array Term := #[]
  /-- the tactic for the sizes and side conditions that are left -/
  tac : Option Syntax := none
  priv : Bool := false
  doc : Option (TSyntax ``Parser.Command.docComment) := none
  /-- the section variables that `include` names -/
  included : Array Expr := #[]

/-- An argument of the definition: its name, its family, and its value in the situation `i`. -/
structure Arg where
  name : Name
  fam : Expr
  val : Expr
  expl : Bool

/-- A local instance `[∀ i, C (α i)]` for each class that exists and has none. -/
partial def withClasses {β : Type} [Inhabited β] (i : Expr) (cs : List Name) (α : Expr) (k : Array Expr → TermElabM β)
    (acc : Array Expr := #[]) :
    TermElabM β := do
  let c :: cs := cs | k acc
  let ty? ← observing? (m := MetaM) do
    unless (← getEnv).contains c do failure
    forallTelescopeReducing (← inferType α) fun ys _ => do
      let t ← mkAppOptM c (#[some (mkAppN α ys)] ++ if c == ``Enc.Injective then #[none] else #[])
      if (← synthInstance? t).isSome then failure
      mkForallFVars (#[i].filter (·.occurs α) ++ ys) t
  let some ty := ty? | withClasses i cs α k acc
  withLocalDecl `inst .instImplicit ty fun h => withClasses i cs α k (acc.push h)

/-- The term `t`, written in the names of the arguments, in the situation `i`. -/
def pointwise (as : Array Arg) (t : Term) (expected : Option Expr := none) : TermElabM Expr := do
  let rec loop (as : List Arg) (ys vs : Array Expr) : TermElabM Expr := do
    let a :: as := as | do
      let e ← withoutErrToSorry (withSynthesize (elabTermEnsuringType t expected))
      return (← instantiateMVars e).replaceFVars ys vs
    if a.fam == a.val && a.fam.isFVar || a.name.hasMacroScopes then loop as ys vs else
      withLetDecl a.name (← inferType a.val) a.val fun y => loop as (ys.push y) (vs.push a.val)
  loop as.toList #[] #[]

/-- What is prescribed for the arguments of the definition. -/
structure Prescribed where
  /-- the section variables that an argument of the same name and type stands for -/
  taken : Array Arg
  /-- the arguments that are no families -/
  plain : NameSet
  /-- the functions that are computed at each argument, not as tables -/
  each : NameSet
  values : NameMap Term

/-- The argument `n : d`, if an instance at hand, a given value or a section variable stands for it. -/
def Prescribed.known (p : Prescribed) (i : Expr) (bs : Array Expr) (as : Array Arg) (n : Name) (d : Expr)
    (bi : BinderInfo) : TermElabM (Option Arg) := do
  if bi.isInstImplicit then
    if as.any fun a => a.fam != a.val && bs.contains a.fam && a.fam.occurs d then return none
    return ← (← synthInstance? d).mapM fun v => return ⟨n, ← family v, v, false⟩
  if let some t := p.values.find? n then
    let v ← pointwise (p.taken ++ as) t d
    return some ⟨n, ← family v, v, bi.isExplicit && (← family v).isFVar⟩
  let some a := p.taken.findRev? (·.name == n) | return none
  return if ← isDefEq d (← inferType a.val) then some { a with expl := bi.isExplicit } else none
where
  family (v : Expr) : MetaM Expr := do if i.occurs v then return (← mkLambdaFVars #[i] v).eta else return v

/-- The binders of `T` as families over `i`. -/
partial def families {β : Type} [Inhabited β] (i : Expr) (p : Prescribed) (T : Expr)
    (k : Array Expr → Array Arg → Expr → TermElabM β) (bs : Array Expr := #[]) (as : Array Arg := #[]) :
    TermElabM β := do
  let .forallE n d b bi := T | k bs as T
  let anon := n.hasMacroScopes && bi.isExplicit
  let listed := return (← observing? (m := MetaM) do synthInstance (← mkAppM ``Enumeration #[d])).isSome
  if ← pure (anon && !p.each.contains `result) <&&> listed then return ← k bs as T
  let withClassesOf (a : Arg) (bs : Array Expr) : TermElabM β := do
    let (f, v) := (a.fam, a.val)
    let b := b.instantiate1 v
    let go (hs : Array Expr) := families i p b k (bs ++ hs) (as.push a)
    let sort := (← whnfR d).getForallBody
    if sort.isSort && !sort.isProp then
      let asked (classes : List Name) (e : Expr) := classes.any (e.isAppOfArity · 1) && e.appArg!.getAppFn == f
      let rows (e : Expr) := e.isAppOfArity ``Matrix 3 && (e.getArg! 0 == v || e.getArg! 1 == v)
      let found (p : Expr → Bool) := (b.find? p).isSome
      let index := found fun e => asked [``Fintype, ``Enumeration, ``Finite] e || rows e
      withClasses i ((if found (asked [``Enc]) then [] else [``Enc, ``Enc.Injective]) ++
        if index && !found (asked [``Enumeration]) then [``Enumeration] else []) v go
    else if d.isConstOf ``Interface then withClasses i [``InterfaceCode] v go
    else if d.isAppOfArity ``Enc 1 then withClasses i [``Enc.Injective] d.appArg! go
    else go #[]
  if let some a ← p.known i bs as n d bi then
    return ← if a.fam.isFVar && a.fam != a.val then withClassesOf a bs
      else families i p (b.instantiate1 a.val) k bs (as.push a)
  let name := if anon then Name.mkSimple s!"x{as.size}" else n
  let plain := p.plain.contains n || bi.isInstImplicit && !i.occurs d
  let ty ← if plain then pure d else mkForallFVars #[i] d
  withLocalDecl name (if bi.isInstImplicit then bi else .implicit) ty fun f =>
    withClassesOf ⟨name, f, if plain then f else mkApp f i, bi.isExplicit⟩ (bs.push f)

/-- `[PRing K]` and `[PField K]` for the families of rings. -/
partial def withRings {β : Type} [Inhabited β] (as : List Arg) (k : Array Expr → TermElabM β)
    (acc : Array Expr := #[]) : TermElabM β := do
  let a :: as := as | k acc
  let tys ← [← player ``Role.field, ← player ``Role.ring].filterMapM fun c => observing? (m := MetaM) do
    unless (← getEnv).contains c && (← isType a.val) && a.fam != a.val do failure
    let t ← mkAppOptM c #[none, a.fam, none, none]
    if (← synthInstance? t).isSome then failure else return t
  withLocalDecls (tys.toArray.map fun t => (`inst, .instImplicit, fun _ => pure t)) fun hs => withRings as k (acc ++ hs)

/-- The name of the judgment for objects of type `α`. -/
def judgeOf (α : Expr) : MetaM Name := do
  return (judgeExt.getState (← getEnv)).getD (headName (← whnfR α)) ``Poly

/-- Whether the first argument of the judgment after the context says if the simulation is exact. -/
def hasMode (J : Name) : MetaM Bool := do
  forallTelescope (← getConstVal J).type fun xs _ => do
    let some x ← xs[1:].toArray.findM? fun x => return (← x.fvarId!.getBinderInfo).isExplicit | return false
    return (← inferType x).getForallBody.isConstOf ``Bool

/-- `J Γ mid (fun i => t)`; `mid k m` gives the `k`-th explicit argument `m` in the middle as a function of `i`, or
leaves it open. -/
def judge (J : Name) (Γ : Expr) (t : Expr) (mid : Nat → Expr → TermElabM (Option Expr)) :
    TermElabM (Expr × Array Expr) := do
  let r ← openedConst J
  unless ← isDefEq r.args[0]! Γ <&&> isDefEq r.args.back! t do failure
  let mut open_ := #[]
  for m in r.explicit.pop.extract 1, k in [0:r.args.size] do
    if let some v ← mid k m then unless ← isDefEq m v do failure
    else unless ← m.mvarId!.isAssigned do open_ := open_.push m
  discard r.rest
  return (← instantiateMVars r.proof, open_)

/-- The hypothesis on an argument: it is computed, or, if it is a function that is no datum or `each` is asked for,
computed from its arguments. -/
def hypothesis (Γ i : Expr) (a : Arg) (J : Name) (mid : Array Expr) (each : Bool) : TermElabM (Option Expr) :=
  observing? do
  let α ← inferType a.val
  if ← pure (a.fam == a.val) <||> isProp α <||> isType a.val <||> return (← isClass? α).isSome then failure
  let at_ (Δ t : Expr) (up : Expr → MetaM Expr) (β : Expr) : TermElabM Expr := do
    let J' ← judgeOf β
    let (e, o) ← judge J' Δ t fun k _ => if J' == J then mid[k]?.mapM (up ·) else pure none
    if o.isEmpty then return e else failure
  unless each do if let some e ← observing? (at_ Γ a.fam pure α) then return e
  forallTelescopeReducing α fun ys β => do
    if ys.isEmpty then failure
    let dom ← inferType (← mkTuple ys)
    if reads ys dom then failure
    let Δ ← mkAppOptM ``Ctx.all #[Γ, ← mkLambdaFVars #[i] dom, none]
    withLocalDeclD `p (situations Δ) fun p => do
      let fst ← mkAppM ``Sigma.fst #[p]
      let args ← members (← mkAppM ``Subtype.val #[← mkAppM ``Sigma.snd #[p]]) ys.size
      at_ Δ (← mkLambdaFVars #[p] (mkAppN (mkApp a.fam fst) args.toArray))
        (fun m => mkLambdaFVars #[p] (mkApp m fst).headBeta) β

/-- Whether a goal that is left may become a hypothesis of the rule. -/
def inferable (Γ : Expr) (as : Array Arg) (ty : Expr) : MetaM Bool := do
  unless (ty.isAppOf ``Poly || ty.isAppOf ``PBd) && ty.getArg! 0 == Γ do return false
  let s := ty.appArg!
  let t := number (if s.isLambda then s.bindingBody!.headBeta else mkApp s (.bvar 0))
  let env ← getEnv
  let rec atom (e : Expr) : Nat → Bool
    | 0 => false
    | k + 1 => e.isApp && e.appArg! == .bvar 0 && as.any (·.fam == e.appFn!) || (field? env e).any (atom ·.1 k)
  let part (e : Expr) := atom e fieldDepth
  return part t || t.isAppOfArity ``Enumeration.list 2 && part t.appFn!.appArg! ||
    t.isAppOfArity ``OfNat.ofNat 3 && part (t.getArg! 0) ||
    t.isAppOfArity ``HPow.hPow 6 && (t.getArg! 4).nat? == some 2 && part t.appArg!

/-- The binders that the statement or the proof use. -/
def needed (bs : Array Expr) (es : Array Expr) : MetaM (Array Expr) := do
  let mut es := es
  let mut out := #[]
  for b in bs.reverse do
    if es.any b.occurs then out := out.push b; es := es.push (← instantiateMVars (← inferType b))
  return out.reverse

/-- A map that is no datum is applied to one more argument. -/
def withArgument {β : Type} (i t R : Expr) (k : Array Arg → Expr → Expr → TermElabM β) : TermElabM β := do
  if (← judgeOf R) != ``Poly || (← synthInstance? (mkApp (.const ``Enc []) R)).isSome then return ← k #[] t R
  let some c ← coerceToFunction? t | k #[] t R
  let .forallE _ d b _ ← whnfR (← inferType c) | k #[] t R
  withLocalDecl `x .implicit (← mkForallFVars #[i] d) fun x =>
    k #[⟨`x, x, mkApp x i, true⟩] (mkApp c (mkApp x i)) (b.instantiate1 (mkApp x i))

/-- Whether `x` is a family over the context `Γ`. -/
def isFamily (Γ x : Expr) : MetaM Bool := do
  let .forallE _ d _ _ ← instantiateMVars (← inferType x) | return false
  return d.headBeta == situations Γ

/-- The context of the section: the variable `Γ`, unless more arguments are named like families over another one. -/
def sectionCtx (names : List Name) (vars : Array Expr) : MetaM (Option Expr) := do
  if names.contains `Γ then return none
  let mut best := none
  let mut most := 0
  for Γ in vars do
    if ← isCtx Γ then
      let hits ← vars.filterM fun x => do pure (names.contains (← x.fvarId!.getUserName)) <&&> isFamily Γ x
      let score := 2 * hits.size + if (← Γ.fvarId!.getUserName) == `Γ then 2 else 1
      if most ≤ score then best := some Γ; most := score
  return best

/-- Taken from the section are the families over `Γ` and the variables that are fixed or that included hypotheses
mention. -/
def prescribed (r : Request) (vars : Array Expr) (Γ i : Expr) : TermElabM Prescribed := do
  let mut p : Prescribed := ⟨#[], {}, {}, {}⟩
  for g in r.given do
    match g with
    | `(polyGiven| fixed $xs*) => p := { p with plain := xs.foldl (·.insert ·.raw.getId) p.plain }
    | `(polyGiven| each $x:ident) => p := { p with each := p.each.insert x.getId }
    | `(polyGiven| ($x:ident := $t)) => p := { p with values := p.values.insert x.getId t }
    | _ => pure ()
  let included ← if vars.contains Γ then r.included.mapM (inferType ·) else pure #[]
  let taken ← vars.filterMapM fun x => do
    let n ← x.fvarId!.getUserName
    if p.plain.contains n then return some ⟨n, x, x, false⟩
    if ← isFamily Γ x then return some ⟨n, x, mkApp x i, false⟩
    return if included.any x.occurs then some ⟨n, x, x, false⟩ else none
  return { p with taken }

/-- Runs `k` without the hypotheses on `Γ` that are neither included nor named. -/
def withoutUnnamed {β : Type} (r : Request) (names : List Name) (vars : Array Expr) (Γ : Expr)
    (k : Array Expr → TermElabM β) : TermElabM β := do
  let text := mkNullNode (r.given ++ r.items.map (·.raw) ++ r.tac.toArray ++ r.head.elim #[] (·.2.map (·.raw)))
  let mut off := #[]
  for x in vars do
    let d ← x.fvarId!.getDecl
    let named := names.contains d.userName || text.hasIdent d.userName ||
      (text.find? fun s => s.isIdent && s.getId.getRoot == d.userName).isSome
    let hypothesis ← pure (!d.binderInfo.isInstImplicit && Γ.occurs d.type) <&&> isProp d.type
    let used ← vars.anyM fun y => do pure (x.occurs (← inferType y)) <&&> notM (isProof y)
    if hypothesis && !(named || used || r.included.contains x) || off.any (·.occurs d.type) then off := off.push x
  withErasedFVars (off.map (·.fvarId!)) (k (vars.filter (!off.contains ·)))

/-- The conclusion of the rule for `f` with everything that it may be stated over. -/
structure Setting where
  f : Name
  r : Request
  Γ : Expr
  i : Expr
  args : Array Arg
  /-- the arguments, after the other families of the section that the conclusion mentions -/
  names : Array Arg
  each : NameSet
  goal : Expr
  binders : Array Expr
  /-- the instances `PRing K` and `PField K`, of which one kind is used -/
  rings : Array Expr

/-- A hypothesis with its name. -/
abbrev Hyp := Name × Expr

/-- The statement, the proof and the hypotheses used; or the goals left, with those that may become hypotheses. -/
abbrev Outcome := Except (MessageData × List Expr) (Expr × Expr × Array Hyp)

/-- Runs `k` in the setting of the rule for `f`. -/
def withSetting {β : Type} [Inhabited β] (f : Name) (r : Request) (vars : Array Expr) (k : Setting → TermElabM β) :
    TermElabM β := do
  withLCtx (← instantiateLCtxMVars (← getLCtx)) (← getLocalInstances) do
  let info ← getConstInfo f
  let us := info.levelParams.map fun _ => Level.zero
  let names := info.type.getForallBinderNames
  let withCtx (k : Expr → TermElabM β) : TermElabM β := do
    if let some Γ ← sectionCtx names vars then k Γ
    else withLocalDecl (if names.contains `Γ then `Δ else `Γ) .implicit (.const ``Ctx []) k
  withCtx fun Γ => withoutUnnamed r names vars Γ fun vars => withLocalDeclD `i (situations Γ) fun i => do
  let p ← prescribed r vars Γ i
  families i p (info.type.instantiateLevelParams info.levelParams us) fun bs args R =>
  withRings args.toList fun rings =>
  withArgument i (mkAppN (.const f us) (args.map (·.val))) R fun xs t R => do
  let args := args ++ xs
  let classes ← (r.given.filterMap fun | `(polyGiven| [$t]) => some t | _ => none).filterMapM fun t => observing? do
    (do mkForallFVars #[i] (← pointwise args ⟨t⟩)) <|> withoutErrToSorry (withSynthesize (elabType t))
  withLocalDecls (classes.map fun t => (`inst, .instImplicit, fun _ => instantiateMVars t)) fun insts => do
  let J ← match r.head, r.kind with
    | some (J, _), _ => pure J
    | _, some `bd => pure ``PBd
    | _, some `unary => pure ``PolyU
    | _, _ => judgeOf R
  let (goal, open_) ← judge J Γ (← mkLambdaFVars #[i] t) fun k m => do
    let α ← inferType m
    if let some e := r.head.bind (·.2[k]?) |>.filter (!·.raw.isOfKind ``Parser.Term.hole) then
      let type ← observing? (m := MetaM) (instantiateForall α #[i])
      return some (← mkLambdaFVars #[i] (← pointwise (p.taken ++ args) e type)).eta
    let n := (← m.mvarId!.getDecl).userName
    let some a := p.taken.findRev? (·.name == n) | return none
    return if ← pure (args.all (·.name != n)) <&&> isDefEq α (← inferType a.fam) then some a.fam else none
  let decls ← open_.mapM fun m => do
    return ((← m.mvarId!.getDecl).userName, BinderInfo.implicit,
      fun _ : Array Expr => (do instantiateMVars (← inferType m) : TermElabM Expr))
  withLocalDecls decls fun os => do
  for m in open_, o in os do m.mvarId!.assign o
  let goal ← instantiateMVars goal
  let binders := #[Γ].filter (!vars.contains ·) ++ vars ++ bs ++ xs.map (·.fam) ++ rings ++ insts ++ os
  k { f, r, Γ, i, args, names := p.taken.filter (·.fam.occurs goal) ++ args, each := p.each, goal, binders, rings }

namespace Setting

variable (s : Setting)

/-- `Poly Γ fun i => e` -/
def poly (e : Expr) : MetaM Expr := do mkAppOptM ``Poly #[s.Γ, none, none, ← mkLambdaFVars #[s.i] e]

/-- The hypothesis that an item of `given` states; it fails if the item speaks of other arguments. -/
def stated (g : Syntax) : TermElabM Hyp := do
  let family (t : Term) (α : Option Expr := none) := return (← mkLambdaFVars #[s.i] (← pointwise s.names t α)).eta
  match g with
  | `(polyGiven| unary $t) => return (`h, ← mkAppM ``PolyU #[s.Γ, ← family t (mkConst ``Nat)])
  | `(polyGiven| bd $t) => return (`h, ← mkAppM ``PBd #[s.Γ, ← family t (mkConst ``Nat)])
  | `(polyGiven| enum $t) => return (`h, ← mkAppOptM (← player ``Role.enum) #[s.Γ, ← family t, none, none])
  | `(polyGiven| ($x:ident : $t)) =>
    return (x.getId, ← instantiateMVars (← withoutErrToSorry (withSynthesize (elabType t))))
  | `(polyGiven| ($_:ident := $_)) => failure
  | `(polyGiven| $t:term) =>
    let e ← pointwise s.names t
    if (← whnfR (← inferType e)).isProp then return (`h, ← mkForallFVars (#[s.i].filter (·.occurs e)) e)
    return (`h, ← s.poly e)
  | _ => failure

/-- The argument of which the judgment `t` speaks. -/
def about (t : Expr) : MetaM (Option Expr) := do
  unless ← isJudgment t do return none
  let f := (number t.appArg!.eta.getLambdaBody).getAppFn
  return if s.args.any (·.fam == f) then some f else none

/-- The hypotheses on the explicit arguments, and what is given; what is given or included on an argument replaces the
former. Second, held back: that an argument is computed which included hypotheses mention. -/
def hyps : TermElabM (Array Hyp × Array Hyp) := do
  let J := s.goal.getAppFn.constName!
  let (_, kinds, _) ← forallMetaTelescope (← getConstVal J).type
  let mid := ((s.goal.getAppArgs.zip kinds).pop.extract 1).filterMap fun (a, b) =>
    if b.isExplicit then some a else none
  let given ← s.r.given.filterMapM fun g => observing? (s.stated g)
  let included ← s.r.included.mapM fun h => do instantiateMVars (← inferType h)
  let covered ← (given.map (·.2) ++ included).filterMapM (s.about ·)
  let own ← s.args.filterMapM fun a => do
    if !a.expl || covered.contains a.fam then return none
    return (← hypothesis s.Γ s.i a J mid (s.each.contains a.name)).map (Name.mkSimple s!"h{a.name}", ·)
  let (back, own) := own.partition fun (_, t) =>
    t.isAppOf ``Poly && t.getArg! 0 == s.Γ && included.any t.appArg!.occurs
  return (own ++ given, back)

/-- One run of `poly` under the hypotheses; `fields`: the rings are taken as fields. -/
def attempt (fields : Bool) (hyps : Array Hyp) : TermElabM Outcome := do
  let off ← s.rings.filterM fun h => return (← inferType h).isAppOf (← player ``Role.field) != fields
  let lctx := (off.push s.i).foldl (·.erase ·.fvarId!) (← getLCtx)
  withLCtx lctx ((← getLocalInstances).filter (!off.contains ·.fvar)) <|
  withLocalDeclsD (hyps.map fun (n, t) => (n, fun _ => pure t)) fun hs => do
  let g ← mkFreshExprSyntheticOpaqueMVar s.goal
  let gs ← Tactic.run g.mvarId! (run (#[⟨mkIdent s.f⟩] ++ s.r.items))
  let more ← gs.filterMapM fun g => g.withContext do
    let t ← Core.betaReduce (← judgment (← instantiateMVars (← g.getType)))
    return if ← inferable s.Γ s.names t then some t else none
  let msg ← addMessageContext (goalsToMessageData gs)
  unless more.isEmpty do return .error (msg, more)
  if let some tac := s.r.tac then if !gs.isEmpty then
    unless ← settled gs do return .error (msg, [])
    let gs ← Tactic.run g.mvarId! do Tactic.setGoals gs; Tactic.evalTactic tac
    unless gs.isEmpty do throwError "derive_poly {s.f}: goals are left\n{goalsToMessageData gs}"
  synthesizeSyntheticMVarsNoPostponing
  let pf ← instantiateMVars g
  if pf.hasExprMVar then return .error (msg, [])
  let bs ← needed (s.binders.filter (!off.contains ·) ++ hs) #[s.goal, pf]
  let used := (hyps.zip hs).filterMap fun (h, x) => if bs.contains x then some h else none
  let explicit ← bs.filterM fun b => return (← b.fvarId!.getBinderInfo).isExplicit
  let proofs ← explicit.filterM fun h =>
    isProof h <&&> notM (bs.anyM fun b => do pure (h.occurs (← inferType b)) <&&> notM (isProof b))
  let bs := bs.filter (!proofs.contains ·) ++ proofs
  withNewBinderInfos ((explicit.filter (!proofs.contains ·)).map (·.fvarId!, .implicit)) do
    return .ok (← mkForallFVars bs s.goal, ← mkLambdaFVars bs pf, used)

/-- The hypothesis `t`, named after the argument of which it speaks. -/
def named (t : Expr) : Hyp :=
  let a? := s.names.find? fun a => t.getAppArgs.any (·.eta == a.fam)
  (.mkSimple s!"h{(a?.map (·.name.toString)).getD ""}", t)

/-- A goal that is left becomes a hypothesis; a number in unary replaces the number in binary. -/
def assume (hyps : Array Hyp) (t : Expr) : MetaM (Array Hyp) := do
  let b := t.appArg!
  let n? := if b.isLambda then (unary? b.bindingBody!).map (Expr.lam `i b.bindingDomain! · .default |>.eta) else none
  let t ← n?.elim (pure t) fun n => mkAppM ``PolyU #[s.Γ, n]
  match hyps.findIdx? fun h => h.2.isAppOf ``Poly && some h.2.appArg!.eta == n? with
  | some j => return hyps.modify j fun h => (h.1, t)
  | none => return if hyps.any (·.2 == t) then hyps else hyps.push (s.named t)

/-- What may be assumed of the arguments: numbers in unary or binary, lists of index types, units of rings. -/
def offers : MetaM (Array Expr) := s.args.flatMapM fun a => do
  let α ← inferType a.val
  if a.fam == a.val then return #[]
  if α.isConstOf ``Nat then return #[← mkAppM ``PolyU #[s.Γ, a.fam], ← mkAppOptM ``Poly #[s.Γ, none, none, a.fam]]
  unless α.isSort do return #[]
  let listed := do mkAppOptM (← player ``Role.enum) #[s.Γ, a.fam, none, none]
  #[listed, do s.poly (← mkNumeral a.val 1)].filterMapM fun m => observing? m

/-- Goals that are left are assumed; if that does not do, all offers are made and taken back where they are not
needed. -/
def solve (fields : Bool) : TermElabM Outcome := do
  let (given, back) ← s.hyps
  let mut hyps := given
  let mut result ← s.attempt fields hyps
  for _ in [0:assumingRounds] do
    let .error (_, more@(_ :: _)) := result | break
    hyps ← more.foldlM (s.assume · ·) hyps
    result ← s.attempt fields hyps
  let .error (msg, _) := result | return result
  let offers := (back ++ (← s.offers).map s.named).filter fun h => !hyps.any (·.2 == h.2)
  result ← s.attempt fields (hyps ++ offers)
  let .ok (_, _, used) := result | return .error (msg, [])
  let binary (h : Hyp) := used.any fun u => u.2.isAppOf ``PolyU && u.2.appArg! == h.2.appArg!.eta && u != h
  let mut kept := used
  for h in used.filter fun h => offers.contains h || binary h do
    if let r@(.ok (_, _, u)) ← s.attempt fields (kept.erase h) then result := r; kept := u
  return result

end Setting

/-- The name, the statement and the proof of the rule for `f`, or the goals that are left. -/
def ruleFor (f : Name) (r : Request) (vars : Array Expr) : TermElabM (Except MessageData (Name × Expr × Expr)) :=
  withSetting f r vars fun s => do
    let solve (fields : Bool) : TermElabM Outcome := do
      let result ← withOptions (SizeTac.poly.sized.set · false) (s.solve fields)
      let .ok (type, _, used) := result | return result
      unless (← getMCtx).userNames.contains unsized do return result
      -- sizes are bounded through types under the hypotheses that the rule has anyway
      let spent ← IO.getNumHeartbeats
      let again ← tryCatchRuntimeEx (withCurrHeartbeats (s.attempt fields used)) fun _ => pure result
      IO.setNumHeartbeats spent
      return if again.toOption.any (·.1 == type) then again else result
    let mut result ← solve false
    let field ← player ``Role.field
    if result matches .error _ then if ← s.rings.anyM fun h => return (← inferType h).isAppOf field then
      result ← solve true
    let J := s.goal.getAppFn.constName!
    let user := privateToUserName f
    let name := (if ours user then user else `QL ++ user).str
      (if J == ``PBd then "bd" else J.getString!.decapitalize)
    let env ← getEnv
    let name := if r.priv || isPrivateName f then mkPrivateName env name else name
    return (result.mapError (·.1)).map fun (type, value, _) => (name, type, value)

/-- Declares the rule for `f`; a random experiment that is not simulated exactly is simulated up to a small error. -/
def derive (f : Name) (r : Request) (vars : Array Expr) (ref : Syntax) : TermElabM Unit := withoutExporting do
  let mut result ← ruleFor f r vars
  if result matches .error _ && r.head.isNone then
    let J ← forallTelescope (← getConstVal f).type fun _ R => judgeOf R
    if ← hasMode J then result ← ruleFor f { r with head := some (J, #[← `(false)]) } vars
  match result with
  | .error msg => throwError "derive_poly {f}: goals are left\n{msg}"
  | .ok (name, type, value) =>
    addThm name (some []) #[] type value
    addDeclarationRangesFromSyntax name ref
    if let some doc := r.doc then addMarkdownDocString name doc
    Attribute.add name `poly (← `(attr| poly))

/-- The word `unary` or `bd`, if it is there. -/
def kindOf (stx : Syntax) : Option Name := (stx.find? (·.isAtom)).map (·.getAtomVal.trimAscii.toString.toName)

/-- `derive_poly f g` declares the rules `f.poly` and `g.poly`. In a section with a context `Γ` they are stated over it,
with the families that are named like arguments, their instances and the included hypotheses. `unary`, `bd` and `as J`
choose another judgment; the list goes to `poly`; after `given` stand further hypotheses (`unary n`, `bd n`, `enum ι`,
a term, `(h : P)`, `[C]`), values `(x := t)`, arguments that are `fixed` and functions that are computed at `each`
argument; the tactic closes the sizes and side conditions that are left. -/
syntax (name := derivePoly) (docComment)? ("private ")? "derive_poly " (&"unary " <|> &"bd ")?
  (ppSpace colGt !(&"given" <|> &"as") ident)+ (" [" term,* "]")? (&" as " ident (ppSpace colGt !&"given" term:max)*)?
  (&" given " polyGiven,+)? (" := " "by " Parser.Tactic.tacticSeq)? : command

@[command_elab derivePoly] def elabDerivePoly : Command.CommandElab := fun stx => do
  let pub := (← Command.getScope).isPublic || !(← getEnv).header.isModule
  let last (s : Syntax) := if s.isOfKind groupKind then s[s.getNumArgs - 1] else s
  let scope ← Command.getScope
  for x in stx[4].getArgs.map last do
    Command.runTermElabM fun vars => withRef x <| withLogging <| withCurrHeartbeats do
      let marked (ids : List Name) := return ids.toArray.filterMap (← read).sectionFVars.find?
      let omitted ← marked scope.omittedVars
      withErasedFVars (omitted.map (·.fvarId!)) do
      let head ← if stx[6].isNone then pure none else
        pure (some (← realizeGlobalConstNoOverloadWithInfo stx[6][1], stx[6][2].getArgs.map (⟨last ·⟩)))
      derive (← realizeGlobalConstNoOverloadWithInfo x) (vars := vars.filter (!omitted.contains ·)) (ref := x)
        { kind := kindOf stx[3], head
          items := stx[5][1].getSepArgs.map (⟨·⟩), given := stx[7][1].getSepArgs
          tac := if stx[8].isNone then none else some stx[8][2], priv := !stx[1].isNone || !pub
          doc := stx[0].getOptional?.map (⟨·⟩), included := ← marked scope.includedVars }

end QL.PolyTac
