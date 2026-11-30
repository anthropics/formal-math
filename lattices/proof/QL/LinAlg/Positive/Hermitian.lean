/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import QL.LinAlg.Form.Residual

/-! # Positive definite Hermitian matrices: quotients by a kernel -/

public section

namespace Matrix

open QL
open scoped ComplexOrder

variable {𝕜 ι κ a b : Type*} [RCLike 𝕜] [Fintype a] [Fintype b] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {H : Matrix ι ι 𝕜} {B : Matrix κ ι 𝕜}

omit [DecidableEq ι] in
private theorem gramOn_col {μ : Type*} (X : Matrix ι μ 𝕜) : gramOn (H.sesq (starRingEnd 𝕜)) X.col = Xᴴ * H * X :=
  gramOn_sesq _ H Xᵀ

/-- The lift `S = H⁻¹ Bᴴ (B H⁻¹ Bᴴ)⁻¹` of the quotient by `ker B` to the orthogonal complement of `ker B`. -/
theorem exists_orthogonal_lift (hH : H.PosDef) (hB : (B * H⁻¹ * Bᴴ).PosDef) : ∃ S : Matrix ι κ 𝕜, B * S = 1 ∧
    H * S = Bᴴ * (B * H⁻¹ * Bᴴ)⁻¹ ∧ Sᴴ * H * S = (B * H⁻¹ * Bᴴ)⁻¹ := by
  have lifts : B * (H⁻¹ * (Bᴴ * (B * H⁻¹ * Bᴴ)⁻¹)) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mul_nonsing_inv _ hB.isUnit_det]
  have left : H * (H⁻¹ * (Bᴴ * (B * H⁻¹ * Bᴴ)⁻¹)) = Bᴴ * (B * H⁻¹ * Bᴴ)⁻¹ :=
    mul_nonsing_inv_cancel_left _ _ hH.isUnit_det
  refine ⟨_, lifts, left, ?_⟩
  rw [Matrix.mul_assoc, left, ← Matrix.mul_assoc, ← conjTranspose_mul, lifts, conjTranspose_one, Matrix.one_mul]

/-- P01, proof of Lemma 10.5 (Additivity): the Gram determinant of a family that begins with a basis of `ker B`. -/
theorem det_gram_fromCols [DecidableEq a] [DecidableEq b] (hH : H.PosDef) (hB : (B * H⁻¹ * Bᴴ).PosDef)
    {A : Matrix ι a 𝕜} (F : Matrix ι b 𝕜) (hA : B * A = 0) {C : Matrix a ι 𝕜} {D : Matrix ι κ 𝕜}
    (h : A * C + D * B = 1) : ((fromCols A F)ᴴ * H * fromCols A F).det =
      (Aᴴ * H * A).det * ((B * F)ᴴ * (B * H⁻¹ * Bᴴ)⁻¹ * (B * F)).det := by
  obtain ⟨S, lifts, left, gram_lift⟩ := exists_orthogonal_lift hH hB
  have split : A * (C * (F - S * (B * F))) = F - S * (B * F) := by
    have in_ker : B * (F - S * (B * F)) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc B S, lifts, Matrix.one_mul, sub_self]
    rw [← Matrix.mul_assoc A, eq_sub_of_add_eq h, Matrix.sub_mul, Matrix.mul_assoc D, in_ker]
    simp
  have orth : Aᴴ * H * (S * (B * F)) = 0 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc H, left, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, ← conjTranspose_mul, hA]
    simp
  have lifted : (S * (B * F))ᴴ * H * (S * (B * F)) = (B * F)ᴴ * (B * H⁻¹ * Bᴴ)⁻¹ * (B * F) := by
    rw [← gram_lift]
    simp only [conjTranspose_mul S, Matrix.mul_assoc]
  rw [← lifted, ← gramOn_col, ← gramOn_col, ← gramOn_col]
  refine det_gramOn_sum (v := (fromCols A F).col) fun j => .of_span ?_ (Set.forall_mem_range.2 fun i => ?_)
  · exact (range_mulVecLin A).le ⟨_, congrFun (congrArg col split) j⟩
  · exact (sesq_row (starRingEnd 𝕜) H Aᵀ (S * (B * F))ᵀ i j).trans (congrFun₂ orth i j)

end Matrix
