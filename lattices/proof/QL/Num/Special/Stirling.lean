/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Stirling
import QL.Comb.Sums
import QL.Num.Logs.Basic

/-! # Stirling's formula -/

public section

namespace Real

open MeasureTheory Stirling
open scoped Nat

variable {n : ℕ}

private theorem stirlingSeq_pos (h : 1 ≤ n) : 0 < stirlingSeq n := Nat.sub_add_cancel h ▸ stirlingSeq'_pos _

private theorem factorial_eq (h : 1 ≤ n) : (n ! : ℝ) = stirlingSeq n * (√(2 * n) * (n / exp 1) ^ n) := by
  rw [stirlingSeq, div_mul_cancel₀ _ (by positivity)]

theorem factorial_le_stirling (h : 1 ≤ n) : n ! ≤ exp 1 * √n * (n / exp 1) ^ n := by
  have le : stirlingSeq n ≤ exp 1 / √2 := by simpa [Nat.sub_add_cancel h] using stirlingSeq'_antitone (n - 1).zero_le
  grw [factorial_eq h, le, sqrt_mul zero_le_two]
  exact le_of_eq (by field)

private theorem log_stirlingSeq_sub_le (h : 1 ≤ n) (j : ℕ) :
    log (stirlingSeq n) - log (stirlingSeq (n + j)) ≤ 1 / (12 * n) - 1 / (12 * (n + j)) := by
  have steps := Finset.sum_range_le_sub (n := j) (fun i : ℕ => (1 : ℝ) / (12 * (n + i))) fun i _ =>
    (log_stirlingSeq_sdiff_le (n + i)).trans_eq (by push_cast; field)
  simpa [add_assoc, Finset.sum_range_sub' fun i => log (stirlingSeq (n + i))] using steps

/-! ## The Gamma function -/

private theorem Gamma_add_half_eq (h : 1 ≤ n) :
    Gamma (n + 1 / 2) = √(2 * π) * (n / exp 1) ^ n * (stirlingSeq (2 * n) / stirlingSeq n) := by
  have duplication := Gamma_mul_Gamma_add_half ((n : ℝ) + 1 / 2)
  rw [add_assoc, add_halves, Gamma_nat_eq_factorial, show 2 * ((n : ℝ) + 1 / 2) = (2 * n : ℕ) + 1 by push_cast; ring,
    Gamma_nat_eq_factorial, factorial_eq h, factorial_eq (n := 2 * n) (by omega), sub_add_cancel_right,
    rpow_neg zero_le_two, rpow_natCast] at duplication
  have pos := stirlingSeq_pos h
  refine mul_right_cancel₀ (by positivity) (duplication.trans ?_)
  push_cast
  rw [sqrt_mul zero_le_two (2 * n), sqrt_mul zero_le_two π, mul_div_assoc, mul_pow, pow_mul' (_ / _ : ℝ) 2 n]
  field_simp

private theorem le_stirlingSeq_div (h : 1 ≤ n) :
    (1 - 1 / (2 * (n : ℝ))) ^ n * exp (1 / 2) ≤ stirlingSeq (2 * n) / stirlingSeq n := by
  have small : 1 / (2 * (n : ℝ)) < 1 := by num
  rw [two_mul n]
  logs [log_stirlingSeq_sub_le h n, stirlingSeq_pos h, stirlingSeq_pos (h.trans (n.le_add_right n)),
    sub_pos.2 small, mul_le_mul_of_nonneg_left (log_one_sub_le (by positivity) small) n.cast_nonneg]

/-- Stirling's formula: `Γ(n/2 + 1) ≥ √(π n) (n / 2e)^(n/2)`. -/
theorem le_Gamma_half (n : ℕ) : √(π * n) * √(n / (2 * exp 1)) ^ n ≤ Gamma (n / 2 + 1) := by
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · have := le_factorial_stirling k
    rw [pow_mul, sq_sqrt (by positivity)]
    push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero, Gamma_nat_eq_factorial, mul_div_mul_left _ _ two_ne_zero]
    convert this using 3
    ring
  · rw [show ((2 * k + 1 : ℕ) : ℝ) / 2 + 1 = (k + 1 : ℕ) + 1 / 2 by push_cast; ring, Gamma_add_half_eq k.succ_pos]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (le_stirlingSeq_div k.succ_pos) (by positivity))
    rw [show 1 - 1 / (2 * ((k + 1 : ℕ) : ℝ)) = (2 * k + 1) / (2 * (k + 1)) by push_cast; field]
    logs

end Real
