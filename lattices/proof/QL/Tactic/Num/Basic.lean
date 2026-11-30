/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tactic.Num.Attr
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Order.Floor.Semifield
public import QL.Tactic.Num.Sign
public import QL.Tactic.Num.Cast
public meta import QL.Tactic.Num.Cast
public meta import QL.Tactic.Num.Attr
public import QL.Tactic.Meta.Arguments

/-! # The tactic `num`

It closes routine comparisons of numbers. Facts on `ℕ`, `ℤ`, `ℚ` and `ℝ≥0` are cast to the type of the goal; then
signs, linear arithmetic, rounding, clearing of denominators and monotonicity (`gcongr`, `bound`) are tried. It never
multiplies two hypotheses. -/

attribute [num Nat.ceil] Nat.le_ceil Nat.ceil_lt_add_one
attribute [num Nat.floor] Nat.floor_le Nat.lt_floor_add_one
attribute [num Int.ceil] Int.le_ceil Int.ceil_lt_add_one
attribute [num Int.floor] Int.floor_le Int.lt_floor_add_one
attribute [num HPow.hPow] Nat.lt_two_pow_self
attribute [num min] min_le_left min_le_right
attribute [num max] le_max_left le_max_right
attribute [num abs] le_abs_self neg_le_abs
attribute [sign] Nat.Prime.pos

public meta section

namespace QL.Numbers

open Lean Meta Elab Tactic Mathlib.Meta Terms

/-- `positivity` that does not unfold definitions when it compares with hypotheses. -/
macro "num_sign" : tactic => `(tactic| with_reducible_and_instances positivity)

/-- Adds a fact to the context of the main goal. -/
def addFact (p : Expr) : TacticM Unit := withMainContext do
  let (_, g) ← (← getMainGoal).note (← mkFreshUserName `num) p
  replaceMainGoal [g]

/-- Adds the comparison `p`, cast to the type `top`. -/
def addCast (top : Expr) (ctx : Casts) (p : Expr) : TacticM Unit := withMainContext do
  let some c ← proved? p | return
  let α := c.carrier
  unless (level α).any (fun k => (level top).any (k ≤ ·)) || top.isConstOf ``Real && α.isConstOf ``NNReal do return
  let q ← liftFact ctx top (← if α == top then pure p else sharpen p)
  unless p.isFVar && (← inferType q) == (← instantiateMVars (← inferType p)) do addFact q

/-- Casts the comparisons of the context, and the goal, to the type `top`. -/
def liftCasts (top : Expr) : TacticM Unit := withMainContext do
  let ctx ← castContext
  (← comparisons).forM (addCast top ctx)
  liftMetaTactic1 (liftGoal ctx top ·)

/-- Adds the facts marked `@[num]` for the subterms of the goal and of the comparisons in the context. -/
def addOccurrenceFacts (top : Expr) : TacticM Unit := withMainContext do
  let ctx ← castContext
  let facts := numExt.getState (← getEnv)
  let inGoal := subterms facts.contains (← instantiateMVars (← getMainTarget))
  let inContext := (← comparisonTypes).flatMap (subterms facts.contains)
  for x in (inGoal ++ inContext).toList.eraseDups do
    let side ← if inGoal.contains x then `(tactic| first | num_sign | linarith) else `(tactic| num_sign)
    for n in ← factsOn (headName x) do
      let some p ← withMainContext (observing? (factAt n x (closeBy · side))) | continue
      (← conjuncts p).forM (addCast top ctx)

/-- Adds the signs of the differences in the goal that follow by linear arithmetic. -/
def addDifferenceSigns : TacticM Unit := withMainContext do
  for x in subterms (· == ``HSub.hSub) (← instantiateMVars (← getMainTarget)) do
    let zero ← mkNumeral (← inferType x) 0
    let sign? (rel : Name) : TacticM (Option Expr) := withMainContext do
      observing? (proveBy (← mkAppM rel #[zero, x]) (← `(tactic| first | omega | linarith)))
    if let some p ← sign? ``LT.lt then addFact p else if let some p ← sign? ``LE.le then addFact p

/-- Adds the signs of the summands of the given comparisons. -/
def addSummandSigns (types : Array Expr) : TacticM Unit := withMainContext do
  for x in (types.flatMap sides |>.flatMap summands).toList.eraseDups do
    unless x.isFVar do
      if let some (_, p) ← observing? (withReducibleAndInstances (Positivity.bestResult x)) then addFact p

/-- The steps that do not descend into the goal. -/
def closeFlat : TacticM Bool := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let run (stx : TacticM Syntax) : TacticM Bool := closes do evalTactic (← stx)
  if ← run `(tactic| first
      | with_reducible assumption | with_reducible rfl | num_sign
      | (norm_cast0; first | omega | (rw [Order.one_le_iff_pos]; num_sign))) then
    return true
  if t.isEq then if ← run `(tactic| first | ring1 | (push_cast; first | done | ring1)) then return true
  if (sides t)[0]?.any (·.isAppOf ``abs) then
    if ← run `(tactic| ((first | rw [abs_le] | rw [abs_lt]); constructor <;> linarith)) then return true
  let linear : TacticM Syntax :=
    if t.isAppOf ``Ne then `(tactic| first | (apply ne_of_lt; linarith) | (apply ne_of_gt; linarith))
    else `(tactic| linarith)
  if ← closes (do addSummandSigns #[t]; evalTactic (← linear)) then return true
  if ← closes (do addDifferenceSigns; evalTactic (← `(tactic| num_sign))) then return true
  run `(tactic| norm_num1)

/-- `closeFlat`; else one step of monotonicity, a split of `|·|` or `field_simp`, and again, to the depth `fuel`; else
`bound`. -/
partial def close (fuel : Nat) (cleared := false) : TacticM Unit := withMainContext do
  if ← closeFlat then return
  let step (cleared : Bool) (stx : TacticM Syntax) : TacticM Bool := closes do
    evalTactic (← stx)
    for g in ← getGoals do
      setGoals [g]
      evalTactic (← `(tactic| intros))
      close (fuel - 1) cleared
  if fuel > 0 then
    if ← step cleared `(tactic| gcongr 1) then return
    if ← step cleared `(tactic| with_reducible_and_instances first
      | apply one_le_pow₀ | apply one_lt_pow₀ | apply le_mul_of_one_le_left | apply le_mul_of_one_le_right
      | apply mul_le_of_le_one_left | apply mul_le_of_le_one_right) then return
    if ← step cleared `(tactic| ((first | rw [abs_le] | rw [abs_lt]); constructor)) then return
    if ← step cleared `(tactic| (simp only [← pow_add, ← pow_mul, ← pow_succ, ← pow_succ']; gcongr 1)) then return
    unless cleared do
      if ← step true `(tactic| field_simp) then return
  guard !(← getMainTarget).cleanupAnnotations.isEq
  evalTactic (← `(tactic| bound))

/-- Proves the main goal: in its own type, and for `ℕ`, `ℤ`, `ℚ` also after a cast to `ℝ`; the depth is 4. -/
def num : TacticM Unit := withMainContext do
  let t := (← instantiateMVars (← getMainTarget)).cleanupAnnotations
  let some α := if t.isFalse then some (mkConst ``Real) else carrier? t
    | throwError "num: the goal is not a comparison"
  let inType (top : Expr) : TacticM Bool := closes do
    liftCasts top
    unless ← closeFlat do
      addOccurrenceFacts top
      withMainContext do addSummandSigns (← comparisonTypes)
      close 4
  if ← closes (do evalTactic (← `(tactic| first | num_sign | omega | assumption_mod_cast | gcongr))) then return
  let mixed := (← comparisonTypes).any fun t => (carrier? t).bind level != some 0
  let weaken : TacticM Unit := do
    evalTactic (← `(tactic| try with_reducible first | apply Nat.le_of_lt_succ | apply Int.le_of_lt_add_one))
  let ok ← match level α with
    | some 3 => inType α
    | some _ => inType α <||> (pure mixed <&&> closes (do weaken; guard (← inType (mkConst ``Real))))
    | none => closes (close 4) <||> (pure (α.isConstOf ``NNReal) <&&> inType (mkConst ``Real))
  unless ok do throwError "num could not close the goal{indentD (← getMainGoal)}"

/-- `num` closes a routine comparison of numbers (or a conjunction of such, under `∀`): it casts the facts of the
context to the type of the goal and uses signs, linear arithmetic, rounding and monotonicity.
`num [h₁, h₂]` adds the facts `h₁`, `h₂` first. -/
syntax (name := numTac) "num" (" [" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| num $[[$hs,*]]?) => focus do
    noteAll hs
    evalTactic (← `(tactic| try simp only [Nat.ceil_le]))
    onParts (← `(Parser.Tactic.tacticSeq| first | apply And.intro | apply Iff.intro)) num

end QL.Numbers
