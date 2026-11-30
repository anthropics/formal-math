/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import QL.Tactic.Small
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Elementary inequalities of ordered fields -/

public section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y κ : K}

theorem le_of_mul_self_le_mul (hy : 0 ≤ y) (h : x * x ≤ y * x) : x ≤ y :=
  le_of_not_gt fun lt => h.not_gt (mul_lt_mul_of_pos_right lt (hy.trans_lt lt))

theorem le_of_forall_le_add_mul {z : K} (hz : 0 ≤ z) (h : ∀ ε, 0 < ε → ε ≤ 1 → x ≤ y + ε * z) : x ≤ y := by
  refine le_of_forall_pos_le_add fun δ hδ => (h (δ / (δ + z)) (by positivity) ?_).trans ?_
  · exact div_le_one_of_le₀ (by linarith) (by positivity)
  · rw [div_mul_eq_mul_div, add_le_add_iff_left, div_le_iff₀ (by positivity)]; nlinarith

/-- The maximum of `a x - κ x²`. -/
theorem mul_le_mul_sq_add (hκ : 0 < κ) (a x : K) : a * x ≤ κ * x ^ 2 + a ^ 2 / (4 * κ) :=
  sub_nonneg.1 ((by positivity : 0 ≤ (2 * κ * x - a) ^ 2 / (4 * κ)).trans_eq (by field))

theorem one_sub_sq_nonneg (h : |x| ≤ 1) : 0 ≤ 1 - x ^ 2 := sub_nonneg.2 ((sq_le_one_iff_abs_le_one x).2 h)

theorem one_sub_two_mul_le_div (h0 : 0 ≤ x) : 1 - 2 * x ≤ (1 - x) / (1 + x) :=
  (le_div_iff₀ (by positivity)).2 (by linarith [mul_self_nonneg x])
