/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Matrix.OpNorm
import QL.Analysis.Matrix.Spectral

/-! # Determinant and inverse of a matrix near the identity -/

public section

namespace Matrix

open scoped Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ} {c : ℝ}

theorem abs_det_le_norm_pow (A : Matrix ι ι ℝ) : |A.det| ≤ ‖A‖ ^ Fintype.card ι := by
  have h := posSemidef_transpose_mul A
  have le : ∏ i, h.1.eigenvalues i ≤ ∏ _i : ι, ‖A‖ ^ 2 := Finset.prod_le_prod₀ (fun i _ => h.eigenvalues_nonneg i)
    fun i _ => (le_abs_self _).trans ((h.1.spectral.abs_le i).trans_eq (l2_opNorm_transpose_mul A))
  rw [← h.1.spectral.det_eq, det_mul, det_transpose, ← sq, Finset.prod_const, ← pow_mul, mul_comm, pow_mul] at le
  exact abs_le_of_sq_le_sq le (by positivity)

variable (h : ‖A - 1‖ ≤ c)
include h

theorem norm_le_of_near_one : ‖A‖ ≤ 1 + c := by
  linarith [norm_le_norm_add_norm_sub' A 1, l2_opNorm_one_le (κ := ι)]

theorem abs_det_le_of_near_one : |A.det| ≤ (1 + c) ^ Fintype.card ι := by
  grw [abs_det_le_norm_pow, norm_le_of_near_one h]

variable (hc : c < 1)
include hc

theorem det_ne_zero_of_near_one : A.det ≠ 0 := by
  simpa [isUnit_iff_isUnit_det] using (Units.oneSub (1 - A) ((norm_sub_rev ..).trans_lt (h.trans_lt hc))).isUnit

/-- The Neumann series. -/
theorem norm_inv_le_of_near_one : ‖A⁻¹‖ ≤ (1 - c)⁻¹ := by
  rw [norm_sub_rev] at h
  have series := tsum_geometric_le_of_norm_lt_one _ (h.trans_lt hc)
  rw [geom_series_eq_inverse _ (h.trans_lt hc), sub_sub_cancel, ← nonsing_inv_eq_ringInverse] at series
  grw [series, l2_opNorm_one_le, sub_self, zero_add, h]
  exact sub_pos.2 hc

theorem le_abs_det_of_near_one : (1 - c) ^ Fintype.card ι ≤ |A.det| := by
  have := (abs_det_le_norm_pow A⁻¹).trans (pow_le_pow_left₀ (norm_nonneg _) (norm_inv_le_of_near_one h hc) _)
  rwa [det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, inv_pow,
    inv_le_inv₀ (abs_pos.2 (det_ne_zero_of_near_one h hc)) (pow_pos (sub_pos.2 hc) _)] at this

end Matrix
