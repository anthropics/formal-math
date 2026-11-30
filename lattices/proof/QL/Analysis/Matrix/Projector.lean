/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Orthogonal
public import QL.Analysis.Matrix.OpNorm
public import QL.LinAlg.Field.Proj
import QL.LinAlg.Euclid.Norm
import QL.LinAlg.Euclid.Projection

/-! # The orthogonal projector `projOn U` -/

public section

namespace Matrix

open QL WithLp
open scoped Norms.L2Operator MatrixOrder

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] {U : Submodule ℝ (EuclideanSpace ℝ ι)}

theorem lin_projOn (U : Submodule ℝ (EuclideanSpace ℝ ι)) (x) : lin (projOn U) x = U.starProjection x := by
  have mem : lin (projOn U) x ∈ U := projOf_mulVec_mem (U.comap (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap) x.ofLp
  refine (U.eq_starProjection_of_mem_of_inner_eq_zero mem fun w hw => ?_).symm
  have fixed : lin (projOn U) w = w := congrArg (toLp 2) (projOf_mulVec hw)
  rw [inner_sub_left, inner_lin, transpose_projOf, fixed, sub_self]

variable (U)

omit [DecidableEq ι] in
theorem isSymm_projOn : (projOn U).IsSymm := transpose_projOf _

omit [DecidableEq ι] in
theorem posSemidef_projOn : (projOn U).PosSemidef := by
  simpa [transpose_projOf, projOf_mul_self] using posSemidef_transpose_mul (projOn U)

theorem projOn_orthogonal : projOn Uᗮ = 1 - projOn U := by
  rw [← projOf_perp]
  refine congrArg projOf (Submodule.ext fun x => .symm (Submodule.mem_perp.trans ?_))
  exact (WithLp.equiv 2 _).symm.forall_congr fun {y} => imp_congr_right fun _ =>
    (EuclideanSpace.inner_eq_dot _ _).symm.congr_left

theorem projOn_le_one : projOn U ≤ 1 := le_iff.2 (projOn_orthogonal U ▸ posSemidef_projOn Uᗮ)

theorem l2_opNorm_projOn_le : ‖projOn U‖ ≤ 1 :=
  (l2_opNorm_le_iff zero_le_one).2 fun x => by rw [lin_projOn, one_mul]; exact U.norm_starProjection_apply_le x

theorem frob_projOn_mul_le (Z : Matrix ι κ ℝ) : frob (projOn U * Z) ≤ frob Z :=
  (frob_mul_le _ Z).trans (mul_le_of_le_one_left (norm_nonneg _) (l2_opNorm_projOn_le U))

variable {U}

variable [DecidableEq κ]

omit [DecidableEq ι] in
/-- `Y Z` projects onto the range of `Y` if `Yᵀ Y Z = Yᵀ`. -/
theorem projOn_range_eq {Y : Matrix ι κ ℝ} {Z : Matrix κ ι ℝ} (h : Yᵀ * Y * Z = Yᵀ) :
    projOn (LinearMap.range (lin Y)) = Y * Z := by
  have fix : (Y * Z)ᵀ * Y = Y := by simpa [Matrix.mul_assoc] using congrArg transpose h
  have symm : (Y * Z).IsSymm := by
    rw [← fix, Matrix.mul_assoc]
    exact isSymm_transpose_mul_self _
  refine IsProj.projOf_eq
    ⟨⟨fun x => ⟨toLp 2 (Z *ᵥ x), congrArg (toLp 2) (mulVec_mulVec ..)⟩, fun x ⟨w, hw⟩ => ?_⟩, symm⟩
  rw [← show Y *ᵥ w = x from congrArg ofLp hw, mulVecLin_apply, mulVec_mulVec, ← symm.eq, fix]

omit [DecidableEq ι] in
theorem projOn_span {Y : Matrix ι κ ℝ} (hY : (Yᵀ * Y).det ≠ 0) :
    projOn (LinearMap.range (lin Y)) = Y * (Yᵀ * Y)⁻¹ * Yᵀ :=
  (projOn_range_eq (mul_nonsing_inv_cancel_left _ _ hY.isUnit)).trans (Matrix.mul_assoc ..).symm

end Matrix
