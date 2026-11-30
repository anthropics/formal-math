/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import QL.Tactic.Small

/-! # Lower triangular matrices with ones on the diagonal -/

public section

namespace Matrix

variable {R ι κ : Type*} [LinearOrder ι] [LinearOrder κ]

/-- `L` is lower triangular with ones on the diagonal. -/
structure IsLowerUnitriangular [Zero R] [One R] (L : Matrix ι ι R) : Prop where
  lower : L.IsLowerTriangular
  diag : ∀ i, L i i = 1

theorem IsLowerTriangular.submatrix [Zero R] {L : Matrix ι ι R} (h : L.IsLowerTriangular) {e : κ → ι}
    (he : StrictMono e) : (L.submatrix e e).IsLowerTriangular := fun _ _ lt => h (he lt)

variable [CommRing R] {L : Matrix ι ι R}

namespace IsLowerUnitriangular

variable (h : L.IsLowerUnitriangular)
include h

/-- The transpose, in the reverse order of the indices. -/
theorem transpose_submatrix {e : κ → ι} (he : StrictAnti e) : (Lᵀ.submatrix e e).IsLowerUnitriangular :=
  ⟨fun _ _ lt => h.lower (he lt), fun _ => h.diag _⟩

variable [Fintype ι]

/-- The first entry that is not zero stays. -/
theorem mulVec_apply {y : ι → R} {i : ι} (zero : ∀ j < i, y j = 0) : (L *ᵥ y) i = y i := by
  rw [mulVec, dotProduct, Fintype.sum_eq_single i fun j ne => ne.lt_or_gt.elim (fun lt => by rw [zero j lt, mul_zero])
    fun lt => by rw [h.lower lt, zero_mul], h.diag, one_mul]

theorem det : L.det = 1 := by simp [det_of_isLowerTriangular L h.lower, h.diag]

theorem inv : L⁻¹.IsLowerUnitriangular := by
  have unit : IsUnit L.det := h.det ▸ isUnit_one
  let := L.invertibleOfIsUnitDet unit
  have lower : L⁻¹.IsLowerTriangular := blockTriangular_inv_of_blockTriangular h.lower
  refine ⟨lower, fun i => ?_⟩
  exact (h.mulVec_apply (y := L⁻¹.col i) fun _ lt => lower lt).symm.trans
    ((congrFun₂ (mul_nonsing_inv L unit) i i).trans (one_apply_eq i))

end IsLowerUnitriangular

end Matrix
