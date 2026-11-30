/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Gaussian
import QL.Num.Field.Half
import QL.Num.Round.Places

/-! # Complex numbers with rational real and imaginary parts -/

public section

namespace QL.QI

@[simp] theorem toC_re (w : QI) : (toC w).re = w.re := rfl

@[simp] theorem toC_im (w : QI) : (toC w).im = w.im := rfl

theorem toC_eq (w : QI) : toC w = w.re + w.im * Complex.I := Complex.ext (by simp) (by simp)

theorem toC_star (w : QI) : toC (star w) = starRingEnd ℂ (toC w) := Complex.ext (by simp) (by simp)

theorem cast_sq (w : QI) : (w.sq : ℝ) = ‖toC w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [sq, pow_two]

/-- The rational test for `|w| ≤ r`. -/
theorem sq_le_iff {w : QI} {r : ℚ} (hr : 0 ≤ r) : w.sq ≤ r ^ 2 ↔ ‖toC w‖ ≤ r := by
  rw [← Rat.cast_le (K := ℝ), cast_sq, Rat.cast_pow, sq_le_sq₀ (norm_nonneg _) (by exact_mod_cast hr)]

theorem norm_round_sub_le (t : ℕ) (z : QI) : ‖(z.round (t + 1)).toC - z.toC‖ ≤ 2⁻¹ ^ t := by
  have part (q : ℚ) : |((toPlaces (t + 1) q : ℚ) : ℝ) - q| ≤ 2⁻¹ ^ (t + 1) :=
    cast_toPlaces (K := ℝ) .. ▸ abs_toPlaces_sub_le ..
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    ((add_le_add (part z.re) (part z.im)).trans_eq (half_pow_succ_add t))

end QL.QI
