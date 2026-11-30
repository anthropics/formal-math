/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Extract.Types
import QL.Poly.Tactic.Code
import QL.Poly.Given.Arguments
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Stack.Errand
import QL.Run.Long.Rules.Cases

/-! # Rules as subroutines

A rule whose hypotheses say that some objects are computed, or some numbers bounded, in the situation of its conclusion
is proved once in the situation in which just these are given (`T.xcore`) and then called. -/

namespace QL.Named

open Lean Meta Terms PolyTac

/-- A rule whose data weigh more is made a subroutine. -/
def heavy : Nat := 30

/-- The weight of storing one long object at the call of a subroutine. -/
def longWeight : Nat := 1000

/-- Abbreviations unfolded until `p` holds of the head. -/
partial def expose (p : Name → Bool) (T : Expr) : MetaM (Option Expr) := do
  let T ← norm T
  let .const c _ := T.getAppFn | return none
  if p c then return T
  (← withReducible (unfoldDefinition? T)).bindM (expose p)

/-- Whether the statements with the head `c` say that something is carried out on the tapes. -/
partial def onTapes (c : Name) : MetaM Bool := do
  if c == ``InFrame then return true
  unless ours c && (← forallTelescopeReducing (← getConstInfo c).type fun _ s => return s.isProp) do return false
  match ← getConstInfo c with
  | .defnInfo v => v.value.getUsedConstants.anyM onTapes
  | .inductInfo v =>
    if v.isRec then return false
    v.ctors.anyM fun k => do ((← getConstInfo k).type.getUsedConstants.erase c).anyM onTapes
  | _ => return false

/-- The theorems of this library on which `c` rests, added to the state. -/
partial def restsOn (c : Name) : StateRefT NameSet MetaM Unit := do
  if (← get).contains c || !ours c then return
  modify (·.insert c)
  if let .thmInfo v ← getConstInfo c then v.value.getUsedConstants.forM restsOn

/-- The rule `f` at the explicit arguments `vs`, as a proof of `A` if that is given; it is used to prove `c`. -/
def callRule (c f : Name) (vs : List Expr) (A : Option Expr := none) : M Expr := do
  let rests ← match (← get).rests.find? f with
    | some s => pure s
    | none => (·.2) <$> (restsOn f).run {}
  modify fun s => { s with rests := s.rests.insert f rests }
  if rests.contains c then throwError "{f} rests on {c}"
  let rule ← openedConst f
  unless rule.explicit.size == vs.length do throwError "cannot call {f}"
  for m in rule.explicit, v in vs do
    unless ← isDefEq (← inferType m) (← inferType v) <&&> isDefEq m v do throwError "cannot call {f}"
  if let some A := A then unless ← isDefEq (← contract rule.concl) A do throwError "{f} does not prove{indentExpr A}"
  let r ← instantiateMVars rule.proof
  if r.hasExprMVar then throwError "cannot call {f}"
  return r

/-- The hypotheses of a rule, taken apart. -/
structure Pieces where
  /-- the arguments of the subroutine, with their values at the call -/
  rest : Array (Expr × Expr) := #[]
  /-- variables for what is computed or bounded, with the proofs at the call -/
  short : Array (Expr × Expr) := #[]
  /-- variables for the long objects, with the proofs at the call and the two bounds for the size -/
  long : Array (Expr × Expr × Expr × Expr) := #[]
  /-- the existential statements that are opened at the call: witness, property, proof -/
  opened : Array (Expr × Expr × Expr) := #[]

/-- Whether `e` mentions of the situation `Γ` only its type of indices. -/
def neutral (Γ e : Expr) : Bool := !(e.replace fun s =>
  if s == situations Γ || s == .proj ``Ctx 0 Γ then some (mkConst ``Unit) else none).containsFVar Γ.fvarId!

/-- Takes the hypothesis `h : T` on `Γ` apart; `k` gets its proof from the pieces. Only with `deep`, bundles and
existential statements are opened and long objects are pieces. -/
partial def takeApart (c : Name) (Γ : Expr) (deep : Bool) (T h : Expr) (s : Pieces) (k : Pieces → Expr → M Expr) :
    M Expr := do
  let T ← norm T
  if neutral Γ T then
    if h.isFVar then return ← k { s with rest := s.rest.push (h, h) } h
    return ← withLocalDeclD `h T fun x => k { s with rest := s.rest.push (x, h) } x
  if let some T ← expose [``Poly, ``PolyT, ``PBd, ``Lng].contains T then
    unless T.getArg! 0 == Γ && (T.getAppArgs.extract 1).all (neutral Γ) do throwError "another situation"
    unless T.isAppOf ``Lng do return ← withLocalDeclD `h T fun x => k { s with short := s.short.push (x, h) } x
    unless deep do throwError "a long object"
    let time ← callRule c ``Lng.size [h]
    let room ← callRule c ``Lng.sizeM [h]
    return ← takeApart c Γ deep (← inferType time) time s fun s time => do
      takeApart c Γ deep (← inferType room) room s fun s room =>
        withLocalDeclD `h T fun x => k { s with long := s.long.push (x, h, time, room) } x
  let height ← if T.isAppOf ``Small then pure none else unfoldDefinition? T
  let deep := deep || height.any (·.isAppOf ``Ctx.Bdd)
  unless deep do throwError "not a piece"
  let .const S _ := T.getAppFn | throwError "not a piece"
  if S == ``Exists then
    let (α, p) := (T.getArg! 0, T.getArg! 1)
    unless neutral Γ α do throwError "a witness in the situation"
    return ← withLocalDeclD `w α fun w => withLocalDeclD `h (p.beta #[w]) fun hw =>
      takeApart c Γ deep (p.beta #[w]) hw { s with rest := s.rest.push (w, w), opened := s.opened.push (w, hw, h) }
        fun s r => do k s (← packing α p w r)
  if S == ``And || ours S && isStructure (← getEnv) S then
    let fields ← fieldTypes S h
    let rec go (i : Nat) (s : Pieces) (rs : Array Expr) : M Expr := do
      let some (p, t) := fields[i]? | k s (mkAppN (← ctorOf T) rs)
      takeApart c Γ deep t p s fun s r => go (i + 1) s (rs.push r)
    return ← go 0 s #[]
  let some T' ← (if ours S then unfoldDefinition? T else pure none) | throwError "not a piece"
  takeApart c Γ deep T' h s k

/-- A proof of `B` from `p : A`, a statement of the same form: by `rule`, or part by part. -/
partial def carry (rule : Name → Expr → Expr → M Expr) (A B p : Expr) : M Expr := do
  let (A, B) := (← norm A, ← norm B)
  if A == B then return p
  let S := headName A
  if ours S then try return ← rule S B p catch _ => pure ()
  if let (.forallE _ T a _, .forallE n T' b bi) := (A, B) then
    return ← withLocalDecl n bi T' fun y => do
      let x ← if ← isProp T then carry rule T' T y else pure y
      mkLambdaFVars #[y] (← carry rule (a.instantiate1 x) (b.instantiate1 y) (mkApp p x))
  if let (some (α, P), some (β, P')) := (A.app2? ``Exists, B.app2? ``Exists) then
    return ← unpacking α P p B fun w h => do packing β P' w (← carry rule (← inferType h) (P'.beta #[w]) h)
  if S == ``And || ours S && isStructure (← getEnv) S then
    return ← withLocalDeclD `h A fun h => do
      let fields ← fieldTypes S h
      let parts ← fieldwise B fun i t => carry rule fields[i]!.2 t fields[i]!.1
      return mkApp (← mkLambdaFVars #[h] parts) p
  if ours S then if let (some A', some B') := (← unfoldDefinition? A, ← unfoldDefinition? B) then
    return ← carry rule A' B' p
  if ← isDefEq A B then return p else throwError "cannot carry over{indentExpr A}"

/-- Declares `c.xcore` and proves `A`, the conclusion of `c` at `xs` on `Γ`, by it; `args` are the arguments of `c` in
terms of the pieces `s`. The long objects are stored one after the other: `stores[j]` holds them after `j` steps. -/
def subroutine (c : Name) (xs args : Array Expr) (A Γ : Expr) (s : Pieces) : M Expr := do
  -- bounds, numbers in unary and lists of indices are given first: a size that is given later counts more
  let format ← s.short.filterM fun (x, _) => do
    let T ← inferType x
    return T.isAppOf ``PBd || T.appArg!.isLambda &&
      [``UnaryNumber.mk, `QL.Enumeration.list].contains (headName T.appArg!.bindingBody!)
  let s := { s with short := format ++ s.short.filter (!format.contains ·) }
  let mut Δ := mkApp (mkConst ``Ctx.bare) (situations Γ)
  let mut le := mkApp (mkConst ``Ctx.Le.bare) Γ
  let mut given : Array (Bool × Expr) := #[]
  let id ← family Γ pure
  let tree (α inst a i : Expr) := mkEnc (α.beta #[i]) (inst.beta #[i]) (a.beta #[i])
  for (x, h) in s.short do
    let T ← inferType x
    let bd := T.isAppOf ``PBd
    let v ← if T.isAppOf ``Poly then family Γ (pure <| tree (T.getArg! 1) (T.getArg! 2) (T.getArg! 3) ·)
      else pure (T.getArg! 1)
    given ← given.mapM fun (b, p) => do
      let n := (if b then ``PBd else ``PolyT) ++ (if bd then `allow else `give)
      return (b, mkApp4 (mkConst n) Δ (← inferType p).appArg! p v)
    given := given.push (bd, mkApp2 (mkConst (if bd then ``PBd.allowed else ``PolyT.given)) Δ v)
    le := mkApp6 (mkConst (if bd then ``Ctx.Le.allow else ``Ctx.Le.give)) Γ Δ id le v h
    Δ := mkApp2 (mkConst (if bd then ``Ctx.allow else ``Ctx.give)) Δ v
  let V ← if let some (x, _) := s.long[0]? then pure ((← inferType x).getArg! 1).eta else pure Γ
  unless V.isFVar do throwError "the long objects are not a variable"
  let on (T W : Expr) := T.replaceFVar V W
  let mut stores := #[V]
  let mut read : Array Expr := #[]
  let mut known := s.long.map (·.2.1)
  let mut before : Array Expr := #[]
  for (x, _, time, room) in s.long, j in [:s.long.size] do
    let T ← inferType x
    unless (T.getArg! 1).eta == V do throwError "different long objects"
    let W ← family Γ fun i =>
      mkAppM ``List.cons #[tree (T.getArg! 4) (T.getArg! 5) (T.getArg! 6) i, stores.back!.beta #[i]]
    let more (ps : Array Expr) (from_ : Nat) := ps.mapIdxM fun l p => do
      callRule c ``Lng.tail [p] (on (← inferType s.long[from_ + l]!.1) W)
    read := (← more read 0).push (← callRule c ``Lng.var [time, room] (on T W))
    before := before.push known[0]!
    known ← more (known.extract 1) (j + 1)
    stores := stores.push W
  let inCore (e : Expr) := ((if s.long.isEmpty then e else on e stores.back!).replaceFVars (s.long.map (·.1)) read)
    |>.replaceFVars ((s.short.map (·.1)).push Γ) ((given.map (·.2)).push Δ)
  let .thmInfo info ← getConstInfo c | throwError "not a theorem"
  let n ← aux c `xcore
  let rest := s.rest.map (·.1)
  let args := (xs.zip args).map fun (x, a) => if x == Γ then Δ else if x == V || x != a then inCore a else a
  let core := mkAppN (mkConst n (info.levelParams.map mkLevelParam)) (s.rest.map (·.2))
  let A' := mkAppN A.getAppFn (A.getAppArgs.map fun a => if a == Γ then Δ else if V == Γ then a else on a stores.back!)
  let env ← getEnv
  try
    addTheorem n info.levelParams (← mkForallFVars rest A')
      (← mkLambdaFVars rest (mkAppN (mkConst c (info.levelParams.map mkLevelParam)) args))
    let A' ← instantiateForall (← inferType core.getAppFn) core.getAppArgs
    let mut p ← carry (fun S B p => callRule c (S ++ `le) [p, le] B) A' (if V == Γ then A else on A stores.back!) core
    for j in (List.range s.long.size).reverse do
      p ← carry (fun S B p => callRule c (S ++ `share) [before[j]!, p] B) (on A stores[j + 1]!) (on A stores[j]!) p
    s.opened.foldrM (init := p) fun (w, hw, h) p => do
      let α ← inferType w
      mkExistsRec α (← mkLambdaFVars #[w] (← inferType hw)) A (← mkLambdaFVars #[w, hw] p) h
  catch ex => setEnv env; throw ex

/-- A proof of `A`, the conclusion of `c` at `xs`, by a subroutine, if the rule has that form and its data, of the
weight `w`, are worth it. -/
def factor (c : Name) (xs : Array Expr) (A : Expr) (w : Nat) : M (Option Expr) := do
  let env ← getEnv
  if inlineAttr.hasTag env c then return none
  let A ← norm A
  let short ← expose (fun S => [``Poly, ``PolyT, ``PBd, ``Small, ``Computes].contains S || callAttr.hasTag env S) A
  let deep ← pure short.isNone <&&> A.getAppFn.constName?.toList.anyM fun S => onTapes S
  let some A := if deep then some A else short | return none
  let some Γ ← A.getAppArgs.findM? fun a => pure a.isFVar <&&> isCtx a | return none
  unless xs.contains Γ && A.getAppArgs.all fun a => a == Γ || neutral Γ a do return none
  let rec go (i : Nat) (s : Pieces) (args hyps : Array Expr) : M Expr := do
    if h : i < xs.size then
      let T ← instantiateMVars (← inferType xs[i])
      if reads hyps T then throwError "a statement on a proof"
      takeApart c Γ deep T xs[i] s fun s r => go (i + 1) s (args.push r) (if r == xs[i] then hyps else hyps.push xs[i])
    else
      if reads hyps A || w ≤ longWeight * s.long.size then throwError "no subroutine"
      subroutine c xs args A Γ s
  try return some (← go 0 {} #[] #[]) catch _ => return none

end QL.Named
