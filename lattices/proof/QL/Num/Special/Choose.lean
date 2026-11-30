/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Special.Exp
public import Mathlib.RingTheory.Polynomial.Pochhammer
import QL.Num.Series.Basic

/-! # Factorials -/

public section

open scoped Nat

/-- The factorial is log-convex. -/
theorem Nat.factorial_sq_le (a d : ℕ) : (a + d)! ^ 2 ≤ d ! * (a + d + a)! := by
  induction a generalizing d with
  | zero => simp [sq]
  | succ a ih =>
    have next : (a + 1 + d)! ^ 2 ≤ (d + 1)! * (a + 1 + d + a)! := by
      simpa only [add_assoc, add_comm 1 d] using ih (d + 1)
    rw [← add_assoc _ a, Nat.factorial_succ (_ + a), mul_left_comm, ← mul_assoc]
    exact next.trans (by rw [d.factorial_succ]; gcongr; omega)

namespace Real

variable {x : ℝ} {k n : ℕ}

theorem div_exp_pow_le_factorial (n : ℕ) : (n / exp 1) ^ n ≤ n ! := by
  have := pow_div_factorial_le_exp n n.cast_nonneg n
  rwa [div_le_comm₀ (by positivity) (exp_pos _), ← exp_one_pow, ← div_pow] at this

theorem pow_div_factorial_le_pow (hx : 0 ≤ x) (n : ℕ) : x ^ n / n ! ≤ (exp 1 * x / n) ^ n := by
  rcases n.eq_zero_or_pos with rfl | h
  · simp
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity) (div_exp_pow_le_factorial n)).trans_eq ?_
  rw [← div_pow]
  congr 1
  field_simp

theorem abs_pow_div_factorial_le (h : 6 * |x| ≤ n) : |x ^ n / n !| ≤ 2⁻¹ ^ n := by
  rw [abs_div, abs_pow, Nat.abs_cast]
  refine (pow_div_factorial_le_pow (abs_nonneg x) n).trans (pow_le_pow_left₀ (by positivity) ?_ n)
  exact div_le_of_le_mul₀ n.cast_nonneg (by norm_num) (by nlinarith [exp_one_lt_three, abs_nonneg x])

/-- The tail of the exponential series. -/
theorem abs_sum_pow_div_factorial_sub_le (h : |x| ≤ n) (k : ℕ) :
    |∑ j ∈ Finset.range (6 * n + k + 1), x ^ j / (j !) - exp x| ≤ 2⁻¹ ^ k :=
  abs_sum_range_sub_le (hasSum_pow_div_factorial x) (fun j hj => abs_pow_div_factorial_le (by num)) k

end Real
