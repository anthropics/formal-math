/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.App.Functions
import QL.Num.Logs.Basic
import QL.Num.Special.ExpIntegers

/-! # Approximations decide whether `e^l ≤ n`; the integer part of a logarithm -/

public section

open Real

namespace QL

variable {l : ℕ}

/-- An approximation decides whether `e^l ≤ n`. -/
theorem exp_le_iff (hl : 1 ≤ l) {n k : ℕ} (hk : 2 * (37 * l ^ 2) ^ (8 * l ^ 2 + 1) < 2 ^ k) :
    exp l ≤ n ↔ app (exp l) k < n := by
  have near := abs_le.1 (app_spec (exp l) k)
  have far : 2⁻¹ ^ k < |exp l - n| := by logs [one_le_mul_abs_exp_sub hl n]
  rw [← Rat.cast_lt (K := ℝ), Rat.cast_natCast]
  rcases lt_abs.1 far with above | below
  · exact iff_of_false (by linarith [pow_pos (inv_pos.2 (two_pos (α := ℝ))) k]) (by linarith)
  · exact iff_of_true (by linarith [pow_pos (inv_pos.2 (two_pos (α := ℝ))) k]) (by linarith)

/-- The integer part of `log n` is `c` or `c - 1`, for the integer `c` next to an approximation of `log n`. -/
theorem floor_log_eq {n c : ℕ} (hc : c = ⌊appUp (log n) 1⌋₊) :
    ⌊log n⌋₊ = if exp c ≤ n then c else c - 1 := by
  have near := appUp_spec (log n) 1
  have nonneg := log_natCast_nonneg n
  rw [← Rat.natFloor_cast (K := ℝ)] at hc
  have lower : ⌊log n⌋₊ ≤ c := hc ▸ Nat.floor_mono near.1
  have upper : c ≤ ⌊log n⌋₊ + 1 := by
    rw [hc, ← Nat.floor_add_one nonneg]
    exact Nat.floor_mono (by linarith [near.2])
  obtain rfl | hn := n.eq_zero_or_pos
  · rw [ite_eq_right (by simpa using exp_pos _)]
    simp only [Nat.cast_zero, log_zero, Nat.floor_zero] at upper ⊢
    omega
  have test : exp c ≤ n ↔ c ≤ ⌊log n⌋₊ := by rw [Nat.le_floor_iff nonneg, le_log_iff_exp_le (mod_cast hn)]
  simp only [test]
  split <;> omega

end QL
