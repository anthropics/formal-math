/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Real.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import QL.Num.Field.Inequality
import QL.Num.Logs.Basic

/-! # The exponential function -/

public section

namespace Real

variable {x y : ℝ} {k n : ℕ}

theorem hasSum_pow_div_factorial (x : ℝ) : HasSum (fun n => x ^ n / n.factorial) (exp x) :=
  exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp x

theorem _root_.Complex.hasSum_pow_div_factorial (z : ℂ) : HasSum (fun n => z ^ n / n.factorial) z.exp :=
  Complex.exp_eq_exp_ℂ ▸ NormedSpace.expSeries_div_hasSum_exp z

/-! ## Against powers -/

theorem two_pow_le_exp (h : 0.694 * n ≤ x) : 2 ^ n ≤ exp x :=
  (log_le_iff_le_exp (by positivity)).1 ((log_le_of_le_two_pow (by positivity) le_rfl).trans h)

theorem exp_neg_le_half_pow_of_mul_le (h : 0.694 * n ≤ x) : exp (-x) ≤ 2⁻¹ ^ n := by
  rw [exp_neg, inv_pow]
  exact inv_anti₀ (by positivity) (two_pow_le_exp h)

theorem exp_neg_le_half_pow (h : n ≤ x) : exp (-x) ≤ 2⁻¹ ^ n :=
  exp_neg_le_half_pow_of_mul_le (by linarith [n.cast_nonneg (α := ℝ)])

theorem exp_neg_pi_mul_le_half_pow (h : 9 / 40 * n ≤ x) : exp (-π * x) ≤ 2⁻¹ ^ n := by
  rw [neg_mul]
  exact exp_neg_le_half_pow_of_mul_le (by nlinarith [pi_gt_d2, n.cast_nonneg (α := ℝ)])

theorem half_pow_le_exp_neg (h : x ≤ 0.693 * n) : 2⁻¹ ^ n ≤ exp (-x) := by
  rw [exp_neg, inv_pow]
  exact inv_anti₀ (exp_pos x) ((le_log_iff_exp_le (by positivity)).1 (h.trans (le_log_of_two_pow_le le_rfl)))

theorem abs_exp_max_sub_le (x : ℝ) (k : ℕ) : |exp (max x (-k)) - exp x| ≤ 2⁻¹ ^ k := by
  rcases le_total x (-k) with h | h
  · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h))]
    linarith [exp_pos x, exp_neg_le_half_pow (le_refl (k : ℝ))]
  · simp [max_eq_left h]

theorem pow_le_exp_natCast (h0 : 0 ≤ x) (h : x ≤ 2.718) (n : ℕ) : x ^ n ≤ exp n := by logs

theorem exp_natCast_le_pow (h : 2.719 ≤ x) (n : ℕ) : exp n ≤ x ^ n := by logs [exp 1 ≤ x]

theorem exp_natCast_le_two_pow (n : ℕ) : exp n ≤ 2 ^ (2 * n) := by
  rw [pow_mul]; exact exp_natCast_le_pow (by norm_num) n

/-- A numerical bound for `exp (-x)` from `e > 2.718`. -/
theorem exp_neg_le_of_le_pow (h : n ≤ x) (hy : 1 ≤ y * 2.718 ^ n) : exp (-x) ≤ y := by
  logs [(mul_pos_iff_of_pos_right (by positivity)).1 (one_pos.trans_le hy)]

theorem two_mul_exp_le (h : x + 1 ≤ y) : 2 * exp x ≤ exp y := by logs

/-! ## Against polynomials -/

theorem exp_neg_le_inv_add_one (h0 : 0 ≤ y) (h : y ≤ x) : exp (-x) ≤ 1 / (y + 1) := by
  rw [exp_neg, one_div]; exact inv_anti₀ (by positivity) (by linarith [add_one_le_exp x])

theorem exp_neg_le_quadratic (h : 0 ≤ x) : exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  rw [exp_neg]
  refine (inv_anti₀ (by positivity) (quadratic_le_exp_of_nonneg h)).trans ?_
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith [pow_nonneg h 4]

theorem exp_le_quadratic (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp x ≤ 1 + x + x ^ 2 := by
  linarith [(abs_le.1 (abs_exp_sub_one_sub_id_le (x := x) (by rwa [abs_of_nonneg h0]))).2]

theorem exp_le_one_add_two_mul (h0 : 0 ≤ x) (h1 : x ≤ 1) : exp x ≤ 1 + 2 * x := by nlinarith [exp_le_quadratic h0 h1]

theorem quartic_le_cosh (x : ℝ) : 1 + x ^ 2 / 2 + x ^ 4 / 24 ≤ cosh x := by
  have := sum_le_hasSum (.range 3) (fun n _ => by rw [pow_mul]; positivity) (hasSum_cosh x)
  norm_num [Finset.sum_range_succ, Nat.factorial] at this
  exact this

theorem exp_mul_one_sub_le (x : ℝ) : exp x * (1 - x) ≤ 1 :=
  (mul_le_mul_of_nonneg_left (one_sub_le_exp_neg x) (exp_pos x).le).trans_eq (by rw [← exp_add]; simp)

theorem inv_one_sub_le_exp (h : x < 1) : (1 - x)⁻¹ ≤ exp (x / (1 - x)) :=
  calc (1 - x)⁻¹ = x / (1 - x) + 1 := by field [(sub_pos.2 h).ne']
    _ ≤ _ := add_one_le_exp _

theorem exp_neg_two_mul_le (h0 : 0 ≤ x) (h : x ≤ 1 / 2) : exp (-(2 * x)) ≤ 1 - x :=
  (le_log_iff_exp_le (by linarith)).1 (by nlinarith [le_log_one_sub h0 h])

theorem one_add_pow_le_exp (h : -1 ≤ x) (n : ℕ) : (1 + x) ^ n ≤ exp (n * x) := by
  rw [exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp x]) n

theorem one_sub_pow_le_exp (h : x ≤ 1) (n : ℕ) : (1 - x) ^ n ≤ exp (-(n * x)) := by
  simpa only [mul_neg, ← sub_eq_add_neg] using one_add_pow_le_exp (neg_le_neg h) n

theorem exp_le_one_sub_pow (h0 : 0 ≤ x) (h : x ≤ 1 / 2) (n : ℕ) : exp (-(2 * (n * x))) ≤ (1 - x) ^ n := by
  rw [mul_left_comm, ← mul_neg, exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le (exp_neg_two_mul_le h0 h) n

theorem exp_neg_two_le_div_pow (k : ℕ) : exp (-2) ≤ (k / (k + 2) : ℝ) ^ k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp
  rw [exp_neg, ← inv_div (k + 2 : ℝ), inv_pow, add_div, div_self (by positivity)]
  gcongr
  exact (one_add_pow_le_exp (neg_one_lt_zero.le.trans (by positivity)) k).trans_eq (by congr 1; field)

theorem one_add_pow_sub_one_le (hx : 0 ≤ x) (h : n * x ≤ 1) : (1 + x) ^ n - 1 ≤ 2 * (n * x) := by
  linarith [one_add_pow_le_exp (by linarith : -1 ≤ x) n, exp_le_one_add_two_mul (by positivity) h]

theorem one_sub_pow_le_half_pow (h : x ≤ 1) (le : k ≤ n * x) : (1 - x) ^ n ≤ 2⁻¹ ^ k :=
  (one_sub_pow_le_exp h n).trans (exp_neg_le_half_pow le)

theorem one_sub_pow_le_exp_of_le (h : x ≤ 1) (le : y ≤ x) (n : ℕ) : (1 - x) ^ n ≤ exp (-(y * n)) :=
  (one_sub_pow_le_exp h n).trans (by rw [mul_comm y]; gcongr)

theorem abs_exp_sub_exp_le {M : ℝ} (hx : exp x ≤ M) (hy : exp y ≤ M) : |exp x - exp y| ≤ M * |x - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x]; exact this hy hx (le_of_not_ge h)
  rw [abs_of_nonneg (sub_nonneg.2 (exp_le_exp.2 h)), abs_of_nonneg (sub_nonneg.2 h)]
  have e : exp y = exp x * exp (y - x) := by rw [← exp_add, add_sub_cancel]
  nlinarith [add_one_le_exp (y - x), exp_pos x]

/-- The maximum of `x ^ p * exp (-a x)`. -/
theorem rpow_mul_exp_neg_le {a p : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hp : 0 < p) :
    x ^ p * exp (-(a * x)) ≤ (p / (a * exp 1)) ^ p := by
  have h : x * exp (-(a * x / p)) ≤ p / (a * exp 1) := by logs [mul_exp_neg_le_exp_neg_one (a * x / p)]
  exact le_of_eq_of_le (by rw [mul_rpow hx (exp_pos _).le]; congr 1; logs) (rpow_le_rpow (by positivity) h hp.le)

theorem pow_mul_exp_neg_le {a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hn : 0 < n) :
    x ^ n * exp (-(a * x)) ≤ (n / (a * exp 1)) ^ n := by
  simpa only [rpow_natCast] using rpow_mul_exp_neg_le hx ha (Nat.cast_pos.2 hn)

theorem exists_pow_le_exp_sq {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∃ C, ∀ r : ℝ, 0 ≤ r → (1 + r) ^ k ≤ C * exp (δ * r ^ 2) := by
  refine ⟨exp (k ^ 2 / (4 * δ)), fun r hr => (one_add_pow_le_exp (by linarith) k).trans ?_⟩
  rw [← exp_add, exp_le_exp, add_comm]
  exact mul_le_mul_sq_add hδ k r

end Real
