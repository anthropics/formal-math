/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Hermite.Ring
import QL.LinAlg.Hermite.Basic

/-! # The Hermite normal form of an integer matrix in the column convention -/

public section

namespace QL

open Matrix

variable {n : ℕ} {H H' N R R' : Matrix (Fin n) (Fin n) ℤ}

theorem isHNF_rowForm : IsHNF (rowForm H) ↔ IsHermiteForm H :=
  isHNF_iff_id.trans isHNFWith_rowForm

/-- Two matrices in normal form that are multiples of each other are equal. -/
theorem IsHermiteForm.eq_of_mul (h : IsHermiteForm H) (h' : IsHermiteForm H') (e : H = H' * R) (e' : H' = H * R') :
    H = H' := by
  have le (H R : Matrix (Fin n) (Fin n) ℤ) : rowSpan (rowForm (H * R)) ≤ rowSpan (rowForm H) :=
    rowForm_mul H R ▸ span_row_mul_le _ _
  rw [← rowForm_rowForm H, (isHNF_rowForm.2 h).eq_of_rowSpan_eq (isHNF_rowForm.2 h')
    (le_antisymm (e ▸ le H' R) (e' ▸ le H R')), rowForm_rowForm]

/-- The columns of `hnfCols N` are a basis of the lattice of the columns of `N`. -/
theorem exists_eq_hnfCols_mul (h : N.det ≠ 0) :
    IsHermiteForm (hnfCols N) ∧ ∃ R : Matrix (Fin n) (Fin n) ℤ, IsUnit R.det ∧ N = hnfCols N * R := by
  have indep : LinearIndependent ℤ (rowForm N).row := linearIndependent_rows_of_det_ne_zero (det_rowForm N ▸ h)
  have rows : rowForm (hnfCols N) = hnf (rowForm N) := rowForm_rowForm _
  refine ⟨isHNF_rowForm.1 (rows ▸ isHNF_hnf indep), rowForm (hnfTransform (rowForm N)),
    by rw [det_rowForm]; exact isUnit_det_hnfTransform indep, ?_⟩
  rw [← rowForm_rowForm (_ * _), rowForm_mul, rowForm_rowForm, rows, hnfTransform_mul indep, rowForm_rowForm]

end QL
