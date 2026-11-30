/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Stmt
public import Crypto.Lang.Syntax.Window
public import Crypto.Lang.Surface.Reify
public import Crypto.Comp.Sig
public meta import Crypto.Lang.Tactic
public import Crypto.Util.List
public import CryptoMeta.Fields

/-! # Calls and loops from their arguments, with the proofs that the arguments are apart -/

namespace Crypto.Lang.Surface

open Lean Meta Elab Term
open Lean.Parser.Term (namedArgument)

public meta section

/-- The type of circuits. -/
def circName : Name := `Crypto.Lang.Circ

/-- The type of statements or of circuits with the given contexts. -/
def progType (isCirc : Bool) (sig : Array Expr) (R W Q : Expr) : Expr :=
  if isCirc then mkAppN (mkConst circName) (sig ++ #[R, Q]) else mkAppN (mkConst ``Stmt) (sig ++ #[R, W, Q])

/-- The type of the programs in a frame. -/
def frameType : M Emit := do
  let s ← read
  return fun F => progType s.isCirc s.sig F.R.expr F.W.expr F.Q.expr

/-- The former `c` of statements, or the former of circuits of the same name, in the frame. -/
def stmt (c : Name) (args : Contexts → Array Expr) : M Emit := do
  let s ← read
  if circName.isPrefixOf c && !s.isCirc then throwError "this is a statement of circuits"
  let c := if !s.isCirc then c else if c == ``Stmt.fresh then circName ++ `anc
    else c.replacePrefix ``Stmt circName
  let some info := (← getEnv).find? c | throwError "`{c}` is not available here (is its module imported?)"
  let names := info.type.getForallBinderNames.takeWhile [`Ω, `Ξ, `Θ, `R, `W, `Q].contains
  return fun F =>
    let known := [`Ω, `Ξ, `Θ, `R, `W, `Q].zip (s.sig.toList ++ [F.R.expr, F.W.expr, F.Q.expr])
    mkAppN (mkAppN (mkConst c) (names.filterMap (List.lookup · known)).toArray) (args F)

/-- The contexts of a callee, as `invoke` and `each` take them. -/
def calleeCtxs : M (Expr → Expr → Expr → Array Expr) :=
  return if (← read).isCirc then fun R _ Q => #[R, Q] else fun R W Q => #[R, W, Q]

/-- A read-only variable `v` with value `e` in `body`. -/
def letR (v : PVar) (e body : Emit) : M Emit :=
  stmt ``Stmt.letR fun F => #[v.kind.toExpr, e F, body { F with R := F.R.push v }]

/-- Run `x`, then declare the variables that its expressions asked for. -/
def declaringTemps (x : M Emit) : M Emit := do
  let s ← x
  (← modifyGet fun u => (u.temps, { u with temps := #[] })).foldrM (fun (v, _, e) s => letR v e s) s

/-- Run `x` on an inner block. -/
def inner {α : Type} (x : M α) : M α := do
  let ts ← modifyGet fun u => (u.temps, { u with temps := #[] })
  let a ← x
  modify fun u => { u with temps := ts }
  return a

/-- The size `k`, computed by `z`, as the value of a variable. -/
def sizeExp (k : Expr) (z : NatExp) : Emit := fun F => F.app ``Exp.nat #[k, z.size k F]

/-- Run `x`, then declare the compound sizes computed at this point and used more than once. -/
def cachingSizes (binders : Array FVarId) (last : Bool) (x : M Emit) : M Emit := do
  let entries ← IO.mkRef #[]
  let s ← withReader (fun s => { s with caches := ⟨entries, binders, last⟩ :: s.caches }) x
  (← entries.get).foldrM (init := s) fun c s => do
    unless (← get).read.contains c.var.id do return s
    modify (·.add c.read)
    if (← get).reread.contains c.var.id then letR c.var (sizeExp c.var.kind.toExpr.appArg! c.value) s else return s

/-- A branch or an inner procedure: outside loops, it computes the sizes that it alone needs. -/
def branch (x : M Emit) (binders : Array FVarId := #[]) : M Emit := do cachingSizes binders (!(← read).inLoop) x

/-- The body of a loop. -/
def loopBody {α : Type} (x : M α) : M α := withReader ({ · with inLoop := true }) x

/-- The value for a variable of the given kind. -/
def elabExp (kind : VarKind) (stx : Syntax) (declare : Bool) : M Emit := withRef stx do
  let zero : M Unit := unless stx.isMissing || stx.isNatLit? == some 0 do
    throwError "only `0` can be assigned here; copy the entries with a loop or a procedure"
  match kind with
  | .idx m =>
    let (i, _) ← reifyNum (← elabLean stx (mkConst ``Nat)) (natPred (mkNatLT · m))
    let small ← flag (mkNatLE m two64) declare
    return fun F => F.app ``Exp.idx (#[m, i F] ++ small)
  | .nat k => let z ← reifySz k; return fun F => F.app ``Exp.nat #[k, z F]
  | .wires _ => throwError "wires cannot be assigned"
  | .data s =>
    if (← whnfShape s).isConstOf ``Shape.one && !stx.isMissing then
      let e ← reifyWord (← elabLean stx (mkConst ``Word))
      return fun F => F.app ``Exp.word #[e F]
    zero
    let z ← reifySz (mkApp (mkConst ``Shape.size) s)
    return fun F => F.app ``Exp.zero #[s, z F]

/-- An argument of a call or of a loop. -/
structure Arg where
  kind : VarKind
  place : Option PPlace := none
  /-- a literal, as a source, or the number of the round -/
  other : Emit := default
  /-- a cursor's direction and stride -/
  cursor : Option (Bool × Emit) := none
  isIndex : Bool := false
deriving Inhabited

/-- A place as an argument. -/
def Arg.of (p : PPlace) : Arg := { kind := p.kind, place := p }

/-- An argument's cells: its variable, the first cell, their number, and bounds on the parts. -/
structure Cells where
  root : PVar
  (lo len : Expr)
  facts : Array Expr

/-- The cells of an argument; `round` is `(n, i, h)` with `h : i < n` in round `i` of a loop. -/
def Arg.cells (a : Arg) (round : Option (Expr × Expr × Expr) := none) : MetaM (Option Cells) := a.place.mapM fun p => do
  let facts := p.steps.filterMap (·.within)
  let (some (up, _), some (n, i, h)) := (a.cursor, round) | return ⟨p.root, p.offset, ← p.size, facts⟩
  let z ← { p with kind := a.kind }.size
  let (j, hj) := if up then (i, h) else
    (mkNatSub n (mkNatAdd i (mkNatLit 1)),
      .proj ``Fin 1 (mkApp2 (mkConst ``Fin.rev) n (mkApp3 (mkConst ``Fin.mk) n i h)))
  return ⟨p.root, mkNatAdd p.offset (mkNatMul j z), z,
    if z.nat?.isSome then facts else facts.push (mkApp4 (mkConst ``elem_end_le) j n hj z)⟩

/-- A term, given the positions of the variables. -/
abbrev Placed := Contexts.Part → Expr

/-- As a term of type `Span`. -/
def Cells.span (a : Cells) : Placed := fun Γ =>
  mkApp3 (mkConst ``Span.mk) (mkNatLit ((Γ.ix? a.root.id).getD 0)) a.lo a.len

/-- As a term of type `List Span`. -/
def Cells.spans (l : List Cells) : Placed := fun Γ =>
  l.foldr (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Span) <| ·.span Γ)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``Span))

/-- The proof of `∀ x ∈ l, p x` from a proof for each entry. -/
def Cells.forall (p : Placed) : List (Cells × Placed) → Placed
  | [], Γ => mkApp2 (mkConst ``List.forall_mem_nil [0]) (mkConst ``Span) (p Γ)
  | (a, h) :: l, Γ => mkApp6 (mkConst ``forall_mem_cons_of) (mkConst ``Span) (p Γ) (a.span Γ) (spans (l.map (·.1)) Γ)
      (h Γ) (Cells.forall p l Γ)

/-- The proof that `a` and `b` are apart. -/
def Cells.apart (a b : Cells) : M Placed := do
  if a.root.id != b.root.id then
    return fun Γ => mkApp3 (mkConst ``Span.apart_of_root) (a.span Γ) (b.span Γ)
      (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``false))
  let goal := mkOr (mkNatLE (mkNatAdd a.lo a.len) b.lo) (mkNatLE (mkNatAdd b.lo b.len) a.lo)
  let h ← prove m!"that two parts of `{a.root.name}` do not overlap" goal (a.facts ++ b.facts)
  return fun Γ =>
    let ix := (a.span Γ).getArg! 0
    mkApp3 (mkConst ``Or.inr) (mkApp3 (mkConst ``Ne [1]) (mkConst ``Nat) ix ix) goal h

/-- The proof that `a` is apart from each of `l`. -/
def Cells.apartFrom (a : Cells) (l : List Cells) : M Placed :=
  Cells.forall (mkApp (mkConst ``Span.Apart) <| a.span ·) <$> l.mapM fun b => return (b, ← a.apart b)

/-- The statement that the entries are pairwise apart, and its proof. -/
def Cells.disjoint (l : List Cells) : M (Placed × Placed) := do
  let app (c : Name) := mkApp2 (mkConst c [0]) (mkConst ``Span) (mkConst ``Span.Apart)
  let proof ← l.tails.foldrM (init := fun _ => app ``List.Pairwise.nil) fun
    | [], rest => pure rest
    | a :: l, rest => do
      let h ← a.apartFrom l
      return fun Γ => mkApp4 (app ``List.Pairwise.cons) (a.span Γ) (spans l Γ) (h Γ) (rest Γ)
  return (fun Γ => mkApp (app ``List.Pairwise) (spans l Γ), proof)

/-- The arguments as a term of type `Args A Γ`, with `Γ`. -/
def mkArgs (κ : Name) (A : Expr) (l : Array Arg) (f : Arg → Expr) : Expr × Expr :=
  l.foldr (fun a (Γ, σ) => (mkApp3 (mkConst ``List.cons [0]) (mkConst κ) a.kind.toExpr Γ,
    mkApp6 (mkConst ``Args.cons [1]) (mkConst κ) A a.kind.toExpr Γ (f a) σ))
    (mkApp (mkConst ``List.nil [0]) (mkConst κ), mkApp2 (mkConst ``Args.nil [1]) (mkConst κ) A)

/-- The proof of `Actuals.Apart`. -/
def apartArgs (rs ws qs : Array Arg) (round : Option (Expr × Expr × Expr)) : M Emit := do
  let cells (l : Array Arg) : M (List Cells) := return (← l.filterMapM (·.cells round)).toList
  let (cr, cw) := (← cells rs, ← cells ws)
  let (hw, hq, hr) := (← Cells.disjoint cw, ← Cells.disjoint (← cells qs), ← cr.mapM (·.apartFrom cw))
  let all (l : Expr) (p : Expr → Expr) : MetaM Expr := withLocalDeclD `x (mkConst ``Span) fun x => do
    mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[l, x]) (p x))
  let (fromAll, allReads) ← withLocalDeclD `l (mkApp (mkConst ``List [0]) (mkConst ``Span)) fun l => do
    let fromAll ← withLocalDeclD `a (mkConst ``Span) fun a => do
      mkLambdaFVars #[l, a] (← all l (mkApp2 (mkConst ``Span.Apart) a))
    withLocalDeclD `p (← mkArrow (mkConst ``Span) (.sort 0)) fun p =>
      return (fromAll, ← mkLambdaFVars #[p, l] (← all l (mkApp p)))
  return fun F =>
    let reads := (cr.zip hr).filter fun (a, _) => (F.W.ix? a.root.id).isSome
    let p := fromAll.beta #[Cells.spans cw F.W]
    (conj [(hw.1 F.W, hw.2 F.W), (hq.1 F.Q, hq.2 F.Q),
      (allReads.beta #[p, Cells.spans (reads.map (·.1)) F.W], Cells.forall (fun _ => p) reads F.W)]).2

/-- An argument in a variable passed before carries its size, for the reversible compiler. -/
def sizedRepeats (rs : Array Arg) : M (Array Arg) := do
  if (← read).isCirc then return rs
  rs.mapIdxM fun i a => do
    let some p@{ kind := .data s, .. } := a.place | return a
    unless (rs.extract 0 i).any (·.place.any (·.root.id == p.root.id)) do return a
    let some z ← sizeWitness? (mkApp (mkConst ``Shape.size) s) | return a
    return { a with place := p.step ⟨s, s, fun F => F.app ``Step.sized #[s, z F], mkNatLit 0, none⟩ }

/-- The call of `callee`. -/
def mkInvoke (rs ws qs : Array Arg) (callee : Expr) : M Emit := do
  let rs ← sizedRepeats rs
  let h ← apartArgs rs ws qs none
  let ctxs ← calleeCtxs
  stmt ``Stmt.invoke fun F =>
    let (R, r) := mkArgs ``Kind (F.app ``Src #[]) rs fun a => a.place.elim (a.other F) (·.src F)
    let (W, w) := mkArgs ``Kind (F.app ``Place #[F.W.expr]) ws (·.place.get!.emit F.W F)
    let (Q, q) := mkArgs ``Shape (F.app ``Wires #[F.Q.expr]) qs (·.place.get!.wires F)
    let σ := F.app ``Actuals.mk #[F.Q.expr, R, W, Q, r, w, q]
    ctxs R W Q ++ #[σ, F.close (F.app ``Actuals.Apart #[R, W, F.Q.expr, Q, σ, rVal, wVal])
      (h F), callee]

/-- `n` rounds of `body`, or those before `stop` holds. -/
def mkEach (rs ws qs : Array Arg) (body n : Expr) (stop : Option Expr) : M Emit := do
  let count ← reifySz n
  let rs ← sizedRepeats rs
  let ctxs ← calleeCtxs
  withLocalDeclD `round (mkConst ``Nat) fun i => withLocalDeclD `round_lt (mkNatLT i n) fun hi => do
  let h ← apartArgs rs ws qs (n, i, hi)
  let isCirc := (← read).isCirc
  if isCirc && stop.isSome then throwError "a loop of a circuit is not left early"
  stmt ``Stmt.each fun F =>
    let arg (c : Name) (Γ : Contexts.Part) (a : Arg) : Expr :=
      let p := a.place.get!
      let walk := match a.cursor, a.kind with
        | some (up, z), .data s | some (up, z), .wires s =>
          F.app ``Walk.cur #[n, p.rootKind, s, toExpr up, p.path F, z F]
        | _, .wires s => F.app ``Walk.fix #[n, p.rootKind, mkApp (mkConst ``Kind.data) s, p.path F]
        | _, k => F.app ``Walk.fix #[n, p.rootKind, k.toExpr, p.path F]
      F.app c #[Γ.expr, n, a.kind.toExpr, p.root.kind.toExpr, Γ.var p.root, walk]
    let (R, r) := mkArgs ``Kind (F.app ``ReadArg #[n]) rs fun a =>
      if a.isIndex then a.other F
      else if a.cursor.isNone then F.app ``ReadArg.fix #[n, a.kind.toExpr, a.place.elim (a.other F) (·.src F)]
      else
        let (c, Γ) := if (F.W.ix? a.place.get!.root.id).isSome then (``ReadArg.inW, F.W) else (``ReadArg.inR, F.R)
        F.app c #[n, a.kind.toExpr, arg ``PlaceArg.mk Γ a]
    let (W, w) := mkArgs ``Kind (F.app ``WriteArg #[n]) ws (arg ``PlaceArg.mk F.W)
    let (Q, q) := mkArgs ``Shape (F.app ``WireArg #[F.Q.expr, n]) qs (arg ``WireArg.mk F.Q)
    let σ := F.app ``LoopArgs.mk #[F.Q.expr, n, R, W, Q, r, w, q]
    let fin := mkApp (mkConst ``Fin) n
    let σi := F.app ``LoopArgs.at #[R, W, F.Q.expr, Q, n, σ, .bvar 0]
    let h := ((h F).abstract #[i, hi]).instantiateRev #[.proj ``Fin 0 (.bvar 0), .proj ``Fin 1 (.bvar 0)]
    let h := F.close (.forallE `i fin (F.app ``Actuals.Apart #[R, W, F.Q.expr, Q, σi, rVal, wVal]) .default)
      (.lam `i fin h .default)
    let cond := mkApp2 (mkConst ``Cond) R W
    let stop := stop.elim (mkApp (mkConst ``none [1]) cond) (mkApp2 (mkConst ``some [1]) cond)
    (ctxs R W Q).push n ++ #[count F, σ, h, body] ++ if isCirc then #[] else #[stop]

/-- The entries of a context given as a list. -/
partial def listEntries (l : Expr) : MetaM (Array Expr) := do
  let l ← whnfD l
  match_expr l with
  | List.nil _ => return #[]
  | List.cons _ k t => return #[k] ++ (← listEntries t)
  | _ => throwError "the context{indentExpr l}\nis not an explicit list"

/-- The names that a `context` or a procedure at the head of `e` gives to its variables. -/
def declaredNames (e : Expr) (part := 0) : MetaM (Option (Array Name)) := do
  return (e.getAppFn.constName?.bind (varNamesExt.find? (← getEnv) · .local)).bind (·[part]?)

/-- The field of a structure given by its definition. -/
def reduceField? (e : Expr) : MetaM (Option Expr) := do
  if let .proj _ i x := e then return ← projectCore? (← whnfD x) i
  readField? e (whnfD ·)

/-- The known entries of a context, with the names a `context` gives them, and the rest. -/
partial def namedEntries (Γ : Expr) (names : List Name := []) : MetaM (Array (Name × Expr) × Option Expr) := do
  let Γ ← instantiateMVars Γ
  if let some Γ ← reduceField? Γ then return ← namedEntries Γ names
  let names ← if names.isEmpty then (·.elim [] Array.toList) <$> declaredNames Γ else pure names
  let l ← whnfD Γ
  match_expr l with
  | List.nil _ => return (#[], none)
  | List.cons _ k t => let (a, rest) ← namedEntries t names.tail; return (#[(names.headD .anonymous, k)] ++ a, rest)
  | _ => return (#[], Γ)

/-- The kinds in the three contexts of a type `Stmt Θ R W Q`. -/
def stmtKinds (type : Expr) : MetaM (Array VarKind × Array VarKind × Array VarKind) := do
  let type ← whnfD type
  if type.isAppOfArity circName 5 then
    return (← (← listEntries type.appFn!.appArg!).mapM VarKind.ofKind, #[], (← listEntries type.appArg!).map .wires)
  let (``Stmt, #[_, _, _, R, W, Q]) := type.getAppFnArgs
    | throwError "not a statement; its type is{indentExpr type}"
  return (← (← listEntries R).mapM VarKind.ofKind, ← (← listEntries W).mapM VarKind.ofKind,
    (← listEntries Q).map .wires)

/-- A new read-only variable, declared before the current statement, as an argument. -/
def tempArg (kind : VarKind) (value : Emit) : M Arg := do
  let v : PVar := { id := ← mkFreshFVarId, name := `x, kind }
  modify fun u => { u with temps := u.temps.push (v, none, value) }
  return .of { root := v }

/-- The size `k` as an argument. -/
def sizeArg (k : Expr) : M Arg := do
  let k ← instantiateMVars k
  if k.hasExprMVar then throwError "cannot infer the size{indentExpr k}"
  if ← isLiteral k then markLiteral k; return { kind := .nat k, other := (·.app ``Src.nat #[k]) }
  unless (← read).caches.isEmpty do discard (usage (reifyNat k))
  let arg (v : PVar) : M Arg := do markRead v; return { Arg.of { root := v } with kind := .nat k }
  if let some (v, _) ← sizeVar? k then return ← arg v
  let (v, z) ← cacheSize k (withoutVars (reifyNat k))
  v.elim (tempArg (.nat k) (sizeExp k z)) arg

/-- An argument for a parameter of the given kind. -/
def elabArg (kind : VarKind) (writable : Bool) (stx : Syntax) : M Arg := withRef stx do
  let mismatch {α : Type} : M α := throwError "expected a variable of kind{indentExpr kind.toExpr}"
  let sameAs (p : PPlace) : M Bool := withReducibleAndInstances (isDefEq p.kind.toExpr kind.toExpr)
  match kind with
  | .nat k => sizeArg k
  | .idx m =>
    let e ← elabLean stx (mkConst ``Nat)
    if let some v ← var? e then
      if ← sameAs { root := v } then markRead v; return .of { root := v }
    if writable then mismatch
    let m ← instantiateMVars m
    if ← isLiteral e then
      let h ← withoutVars (prove "a bound" (mkNatLT e m))
      pure { kind, other := (·.app ``Src.idx #[m, mkApp3 (mkConst ``Fin.mk) m e h]) }
    else tempArg (.idx m) (← elabExp (.idx m) stx true)
  | .data s | .wires s =>
    let word ← pure (kind matches .data _) <&&> (·.isConstOf ``Shape.one) <$> whnfShape s
    let e ← elabLean stx (if word then some (mkConst ``Word) else none)
    match ← place? e with
    | some p =>
      unless (p.kind matches .wires _) == (kind matches .wires _) && (p.kind matches .wires _ | .data _) do mismatch
      pure { Arg.of (← p.cast s) with kind }
    | none =>
      if ← pure writable <||> notM (isDefEq s (mkConst ``Shape.one)) then mismatch
      if ← isLiteral e then pure { kind, other := (·.app ``Src.word #[e]) } else
      let x ← reifyWord e
      tempArg kind fun F => F.app ``Exp.word #[x F]

/-- A call of `f`: the program's arguments come last, a `context`'s variables go by name. -/
def elabCall (f : Term) (args : Array Syntax) : M Emit := do
  let saved ← Term.saveState
  let plain ← if f.raw.isIdent then resolveId? f else pure none
  let type ← inferType (← plain.getDM (withoutErrToSorry (elabTerm f none)))
  let (params, infos, type) ← forallMetaTelescopeReducing type
  let explicit ← ((params.zip infos).filter (·.2.isExplicit)).mapM fun (x, _) => do
    let d ← x.mvarId!.getDecl
    let some (.const tac _) := d.type.getAutoParamTactic?
      | return (d.userName, ← pure !d.type.isOptParam <&&> isProp d.type)
    let script ← ofExcept (evalSyntaxConstant (← getEnv) (← getOptions) tac)
    return (d.userName, (script.find? (·.isOfKind ``indexBound)).any (·[1].isNone))
  let type ← whnfD type
  let isCirc := type.isAppOf circName
  let (r, w, q) ← stmtKinds type
  let shared ← (type.getAppArgs.extract 3).flatMapM fun Γ => return (← namedEntries Γ).1.map (·.1)
  saved.restore
  let m := (((r ++ w ++ q).zip shared).filter fun (k, x) => x.isAnonymous && !k matches .nat _).size
  let named := args.filter (·.isOfKind ``namedArgument)
  let args := args.filter (!·.isOfKind ``namedArgument)
  if args.size < m then throwError "expected {m} variables or parts of variables as the last arguments"
  let omitted := (explicit.filter fun (x, _) => !named.any (·[1].getId == x)).extract (args.size - m)
  let named := named ++ (← (omitted.filter (·.2)).mapM fun (x, _) =>
    (·.raw) <$> `(namedArgument| ($(mkIdent x) := by index_bound)))
  let (R, W, Q) := (← mkFreshExprMVar (mkConst ``Ctx), ← mkFreshExprMVar (mkConst ``Ctx),
    ← mkFreshExprMVar (mkApp (mkConst ``List [0]) (mkConst ``Shape)))
  let type := progType isCirc (← read).sig R W Q
  let (callee, rs, ws, qs) ← withoutErrToSorry <| withSynthesize do
    let callee ← withoutVars <|
      elabTermEnsuringType (Syntax.mkApp f (.mk (named ++ args.extract 0 (args.size - m)))) type
    let (r, w, q) ← stmtKinds type
    let mut stx := (args.extract (args.size - m)).toList
    let mut todo := #[]
    for (k, i) in (r ++ w ++ q).zipIdx do
      if k matches .nat _ then todo := todo.push (k, false, .missing)
      else if !shared[i]!.isAnonymous then todo := todo.push (k, r.size ≤ i, (mkIdentFrom f shared[i]!).raw)
      else todo := todo.push (k, r.size ≤ i, stx.head!); stx := stx.tail
    let first ← todo.mapM fun (k, wr, s) => if k matches .nat _ | .idx _ then pure none else some <$> elabArg k wr s
    synthesizeSyntheticMVarsUsingDefault
    let all ← (todo.zip first).mapM fun ((k, wr, s), a) => do
      let a ← a.getDM (elabArg (← k.instantiate) wr s)
      return { a with kind := ← a.kind.instantiate }
    pure (callee, all.extract 0 r.size, all.extract r.size (r.size + w.size), all.extract (r.size + w.size))
  let callee ← zetaDeltaFVars (← instantiateMVars callee) (← read).lets
  unless ← isStatic callee do throwError "the parameters of a procedure cannot depend on variables"
  let inCirc := (← read).isCirc
  if inCirc && !isCirc then throwError "a circuit can only call circuits"
  for a in ws do markWritten a.place.get!.root
  mkInvoke rs ws qs (← if isCirc && !inCirc then mkAppM (circName ++ `toStmt) #[callee] else pure callee)

/-- A gate by its usual name. -/
def elabGate (name : Name) (args : Array Syntax) : M (Option Emit) := do
  let wires : M (Array Arg) := args.mapM (elabArg (.wires (mkConst ``Shape.one)) true)
  let one (g : Name) : M (Option Emit) := do
    let #[q] ← wires | throwError "expected one qubit"
    stmt ``Stmt.gate₁ fun F =>
      #[mkConst g, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 1), q.place.get!.wires F]
  let many (c : Name) (n : Nat) : M (Option Emit) := do
    let qs ← wires
    unless qs.size == n do throwError "expected {n} qubits"
    let h ← Cells.disjoint (← qs.filterMapM (·.cells)).toList
    stmt c fun F =>
      let ws := qs.map (·.place.get!.wires F)
      let parts := ws.foldr (init := mkApp (mkConst ``List.nil [0]) (mkConst ``Span)) fun w =>
        mkApp3 (mkConst ``List.cons [0]) (mkConst ``Span)
          (F.app ``Wires.span #[F.Q.expr, mkConst ``Shape.one, rVal, wVal, w])
      ws.push (F.close (mkApp (h.1 F.Q).appFn! parts) (h.2 F.Q))
  let phase (k : Expr) (q : Syntax) : M (Option Emit) := do
    let q ← elabArg (.wires (mkConst ``Shape.one)) true q
    stmt (circName ++ `phase) fun F => #[k, q.place.get!.wires F]
  if let some d := (← getLCtx).findFromUserName? name then
    let t := d.type.getForallBody
    if t.isAppOf ``Stmt || t.isAppOf circName then return none
  match name, args with
  | `X, _ => one ``Gate.x | `H, _ => one ``Gate.h | `S, _ => one ``Gate.s | `T, _ => one ``Gate.t
  | `Z, #[q] => phase (mkNatLit 4) q
  | `phase, #[k, q] => phase (← elabLean k (mkConst ``Nat)) q
  | `CNOT, _ => many ``Stmt.cnot 2 | `CCX, _ => many ``Stmt.ccx 3
  | _, _ => return none

/-- An oracle call on a query followed by room for the answer. -/
def elabAsk (o p : Syntax) : M Emit := do
  let #[Ω, Ξ, Θ] := (← read).sig | unreachable!
  let o ← elabLean o Ω
  let p ← reifyPlace (← elabLean p none)
  markWritten p.root
  let width (f : Name) := mkApp4 (mkConst f) Ω Ξ Θ o
  let len (f : Name) := mkApp (mkConst ``words) (width f)
  let size (f : Name) : M Emit := return (← sizeWitness? (width f)).getD (·.app ``Sz.lit #[width f])
  let s ← p.shape
  let vec? (t : Expr) : M Expr := do
    let_expr Shape.vec n u := ← whnfShape t | throwError "expected a pair of vectors, found{indentExpr s}"
    unless (← whnfShape u).isConstOf ``Shape.one do throwError "expected vectors of words, found{indentExpr s}"
    return n
  let_expr Shape.prod a b := s | throwError "expected a pair of vectors, found{indentExpr s}"
  let (a, b) := (← vec? a, ← vec? b)
  let eq (n m : Expr) : M Expr := do
    if ← isDefEq n m then mkEqRefl n else withoutVars (prove "that the length fits the oracle" (mkNatEq n m))
  let (ha, hb) := (← eq a (len ``QSig.inW), ← eq b (len ``QSig.outW))
  let (za, zb) := (← size ``QSig.inW, ← size ``QSig.outW)
  stmt ``Stmt.call fun F => #[a, b, o, p.emit F.W F, mkExpectedPropHint ha (mkNatEq a (len ``QSig.inW)),
    mkExpectedPropHint hb (mkNatEq b (len ``QSig.outW)), za F, zb F]

/-- A coherent oracle call. -/
def elabQask (o q : Syntax) : M Emit := do
  let #[Ω, Ξ, Θ] := (← read).sig | unreachable!
  let o ← elabLean o Ξ
  let q ← reifyPlace (← elabLean q none)
  let .wires s := q.kind | throwError "expected wires"
  let (size, block) := (← sizeOf s, mkApp4 (mkConst ``QSig.block) Ω Ξ Θ o)
  let h ← if ← isDefEq size block then mkEqRefl size else
    withoutVars (prove "that the wires fit the oracle" (mkNatEq size (← whnfR block)))
  let pos ← withoutVars (prove "that there is a wire" (mkNatLT (mkNatLit 0) size))
  let k := mkApp (mkConst ``Shape.size) s
  stmt ``Stmt.qcall fun F => #[s, o, q.wires F, mkExpectedPropHint h (mkNatEq k block),
    mkExpectedPropHint pos (mkNatLT (mkNatLit 0) k)]

end

end Crypto.Lang.Surface
