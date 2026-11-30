/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Special.Exp

/-! # The numbers behind repeated trials -/

public section

namespace QL

open Real

variable {m k : ℕ}

/-- `m/p` runs bring the probability of failure from `1 - p` to `2^-m`. -/
theorem ofReal_one_sub_pow_le {p : ℝ} (hp : p ≤ 1) (h : m ≤ p * k) :
    ENNReal.ofReal (1 - p) ^ k ≤ .ofReal (2⁻¹ ^ m) := by
  rw [← ENNReal.ofReal_pow (sub_nonneg.2 hp)]
  exact ENNReal.ofReal_le_ofReal (one_sub_pow_le_half_pow hp (mul_comm p k ▸ h))

/-- All of `k` trials fail, each with probability `p`. -/
theorem pow_le_exp_add {p a b : ℝ} (hp : p ∈ Set.Icc 0 1) (le : p ≤ 1 - a + b) (hb : 0 ≤ b) (k : ℕ) :
    p ^ k ≤ k * b + exp (-(k * a)) := by
  rw [← mul_neg, exp_nat_mul]
  rcases le_total p (exp (-a)) with h | h
  · exact (pow_le_pow_left₀ hp.1 h k).trans (le_add_of_nonneg_left (by positivity))
  have near : |p - exp (-a)| ≤ b := (abs_of_nonneg (sub_nonneg.2 h)).trans_le (by linarith [one_sub_le_exp_neg a])
  have factor : max |p| |exp (-a)| ^ (k - 1) ≤ 1 := by
    rw [abs_of_nonneg hp.1, abs_exp, max_eq_left h]
    exact pow_le_one₀ hp.1 hp.2
  refine sub_le_iff_le_add.1 ((le_abs_self _).trans ((abs_pow_sub_pow_le ..).trans ?_))
  calc _ ≤ b * k * 1 := by gcongr
    _ = _ := by ring

end QL
