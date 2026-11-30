/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tactic.Num.Attr
public import QL.Tactic.Num.Read
public meta import QL.Tactic.Num.Read
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import QLMeta.Rule
public import QLMeta.Run

/-! # Casts: comparisons are moved up in the tower `ℕ, ℤ, ℚ, ℝ` (and from `ℝ≥0`), casts are moved inside -/

attribute [real_cast] Nat.cast_natAbs Nat.succ_eq_add_one

public meta section

namespace QL.Numbers

open Lean Meta Mathlib Terms

/-- The rule that compares the casts of two numbers of a type. -/
def castRule? : Name → Ineq → Option Name
  | ``Nat, .eq => ``Nat.cast_inj | ``Nat, .le => ``Nat.cast_le | ``Nat, .lt => ``Nat.cast_lt
  | ``Int, .eq => ``Int.cast_inj | ``Int, .le => ``Int.cast_le | ``Int, .lt => ``Int.cast_lt
  | ``Rat, .eq => ``Rat.cast_inj | ``Rat, .le => ``Rat.cast_le | ``Rat, .lt => ``Rat.cast_lt
  | ``NNReal, .eq => ``NNReal.coe_inj | ``NNReal, .le => ``NNReal.coe_le_coe | ``NNReal, .lt => ``NNReal.coe_lt_coe
  | _, _ => none

/-- A proof of `t' ↔ t`, where `t'` compares the casts to `β` of the sides of `t`. -/
def castIff? (β t : Expr) : MetaM (Option Expr) := observing? do
  let some c := (comparison? t).filter (·.carrier != β) | failure
  let some rule := castRule? c.carrier.constName c.rel | failure
  let fit (r : Opened) : MetaM Unit := do
    guard (← isDefEq (carrier? r.concl.appFn!.appArg!).get! β)
    for x in sides r.concl.appArg!, y in #[c.lhs, c.rhs] do x.mvarId!.assign y
  let iff ← instantiate (← mkConstWithFreshMVarLevels rule) fit fun _ => failure
  let iff ← if c.isNe then mkAppM ``Iff.ne #[iff] else if c.negated then mkAppM ``Iff.not #[iff] else pure iff
  guard (← withReducibleAndInstances (isDefEq (← inferType iff).appArg! t))
  return iff

/-- Adds the rules that move comparisons in `ℕ`, `ℤ` and `ℚ` to `ℝ`, also below binders. -/
def addCastRules (set : SimpTheorems) : MetaM SimpTheorems :=
  ([``Nat, ``Int, ``Rat].product [``Eq, ``Ne, ``LE.le, ``LT.lt]).foldlM (init := set) fun set (α, r) =>
    withLocalDeclsDND #[(`a, mkConst α), (`b, mkConst α)] fun xs => do
      let some iff ← castIff? (mkConst ``Real) (← mkAppM r xs) | failure
      set.add (.other (α ++ r)) #[] (← mkLambdaFVars xs iff) (inv := true)

/-- The rules `push_cast` and `real_cast`. -/
def castSets : MetaM SimpTheoremsArray :=
  #[`push_cast, `real_cast].mapM fun s => do (← (← getSimpExtension? s).getDM failure).getTheorems

/-- The rules for casts, and what they have rewritten in the context that ends with the given variable. -/
structure Casts where
  rules : Simp.Context
  seen : IO.Ref (Option FVarId × Simp.Cache)

/-- The rules for casts, with differences of natural numbers. -/
def castContext : MetaM Casts := do
  let differences ← [``Nat.cast_sub, ``Nat.cast_pred].foldlM (·.addConst ·) ({} : SimpTheorems)
  let rules ← Simp.mkContext { failIfUnchanged := false } ((← castSets).push differences) (← getSimpCongrTheorems)
  return ⟨rules, ← IO.mkRef (none, {})⟩

/-- Side conditions of casts, such as `b ≤ a` for `↑(a - b)`. -/
def castDischarge (t : Expr) : SimpM (Option Expr) := do
  if let some p ← Simp.dischargeDefault? t then return some p
  unless (carrier? t).any (·.isConstOf ``Nat) do return none
  (observing? (Elab.Term.TermElabM.run' do proveBy t (← `(tactic| omega))) : MetaM _)

/-- `e` with the casts moved inside. -/
def pushCasts (ctx : Casts) (e : Expr) : MetaM Simp.Result := do
  if (e.find? fun x => isCast x && !x.appArg!.isFVar || x.isHeadBetaTarget || x.isLet).isNone then return { expr := e }
  let last := (← getLCtx).lastDecl.map LocalDecl.fvarId
  let (before, cache) ← ctx.seen.get
  let (r, s) ← simpCore e ctx.rules #[] castDischarge { cache := if before == last then cache else {} }
  ctx.seen.set (last, s.cache)
  return r

/-- The comparison `p` as a comparison in `β`. -/
def liftFact (ctx : Casts) (β p : Expr) : MetaM Expr := do
  let iff? ← castIff? β (← instantiateMVars (← inferType p))
  let p ← iff?.elim (pure p) fun iff => do
    let t ← inferType iff
    return mkApp4 (mkConst ``Iff.mpr) t.appFn!.appArg! t.appArg! iff p
  let r ← pushCasts ctx (← instantiateMVars (← inferType p))
  mkExpectedTypeHint (← r.mkEqMP p) r.expr

/-- The goal as a comparison in `β`. -/
def liftGoal (ctx : Casts) (β : Expr) (g : MVarId) : MetaM MVarId := g.withContext do
  let iff? ← castIff? β (← instantiateMVars (← g.getType))
  let g ← iff?.elim (pure g) fun iff => do
    let g' ← mkFreshExprSyntheticOpaqueMVar (← inferType iff).appFn!.appArg!
    g.assign (← mkAppM ``Iff.mp #[iff, g'])
    return g'.mvarId!
  applySimpResultToTarget g (← g.getType) (← pushCasts ctx (← instantiateMVars (← g.getType)))

end QL.Numbers
