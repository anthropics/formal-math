/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import QL.Num.Logs.Basic

/-! # Angles: reduction modulo `2 π`, half angles, small angles -/

public section

namespace Real

theorem abs_sub_round_two_pi {x y : ℝ} (h : |y - x / (2 * π)| ≤ 1) : |x - round y * (2 * π)| ≤ 12 := by
  have turns : |x / (2 * π) - round y| ≤ 3 / 2 := by
    linarith [abs_sub_le (x / (2 * π)) y (round y), abs_sub_comm y (x / (2 * π)), abs_sub_round y]
  rw [show x - round y * (2 * π) = (x / (2 * π) - round y) * (2 * π) by field_simp, abs_mul, abs_of_pos two_pi_pos]
  nlinarith [pi_le_four, pi_pos, abs_nonneg (x / (2 * π) - round y)]

private theorem eq_two_mul_arctan {θ : ℝ} (h : |θ| ≤ π / 2) : θ = 2 * arctan (sin θ / (1 + cos θ)) := by
  obtain ⟨lower, upper⟩ := abs_le.1 h
  have h0 : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have e : sin θ / (1 + cos θ) = tan (θ / 2) := by
    rw [tan_eq_sin_div_cos, ← mul_div_cancel₀ θ two_ne_zero, sin_two_mul, cos_two_mul,
      mul_div_cancel_left₀ _ two_ne_zero]
    field_simp; ring
  rw [e, arctan_tan (by linarith [pi_pos]) (by linarith [pi_pos])]; ring

/-- The tangent of half the angle whose tangent is `x`. -/
noncomputable abbrev tanHalf (x : ℝ) : ℝ := x / (1 + √(1 + x ^ 2))

theorem arctan_eq_two_mul (x : ℝ) : arctan x = 2 * arctan (tanHalf x) := by
  conv_lhs =>
    rw [eq_two_mul_arctan (abs_le.2 ⟨(neg_pi_div_two_lt_arctan x).le, (arctan_lt_pi_div_two x).le⟩), sin_arctan,
      cos_arctan]
  congr 2
  unfold tanHalf
  field_simp
  ring

theorem abs_tanHalf_le_one (x : ℝ) : |tanHalf x| ≤ 1 := by
  rw [abs_div, abs_of_pos (show 0 < 1 + √(1 + x ^ 2) by positivity)]
  logs [abs_le_sqrt (show x ^ 2 ≤ 1 + x ^ 2 by linarith)]

theorem abs_tanHalf_le_half (x : ℝ) : |tanHalf x| ≤ |x| / 2 := by
  rw [abs_div, abs_of_pos (show 0 < 1 + √(1 + x ^ 2) by positivity)]
  logs [1 ≤ √(1 + x ^ 2)]

theorem arcsin_eq_two_mul {x : ℝ} (h : |x| ≤ 1) : arcsin x = 2 * arctan (x / (1 + √(1 - x ^ 2))) := by
  obtain ⟨lower, upper⟩ := abs_le.1 h
  conv_lhs =>
    rw [eq_two_mul_arctan (abs_le.2 ⟨neg_pi_div_two_le_arcsin x, arcsin_le_pi_div_two x⟩), sin_arcsin lower upper,
      cos_arcsin]

theorem abs_arctan_le_two (x : ℝ) : |arctan x| ≤ 2 :=
  abs_le.2 ⟨by linarith [neg_pi_div_two_lt_arctan x, pi_le_four], by linarith [arctan_lt_pi_div_two x, pi_le_four]⟩

end Real
