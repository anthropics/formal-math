/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
public import QL.LinAlg.Span.Rows
import QL.LinAlg.Field.Perp
import QL.LinAlg.Field.Rank
import QL.LinAlg.Span.Basic

/-! # Matrices that differ by an invertible factor -/

public section

namespace Matrix

open Submodule

variable {K ι κ : Type*} [Field K] {A : Matrix ι κ K}

/-- Matrices of one shape with the same row space differ by row operations. -/
theorem rowEquivalent_of_span_eq [Fintype ι] [DecidableEq ι] [Fintype κ] {A R : Matrix ι κ K}
    (h : span K (Set.range R.row) = span K (Set.range A.row)) : A.RowEquivalent R := by
  have ker : LinearMap.ker A.mulVecLin = LinearMap.ker R.mulVecLin := by rw [← perp_span_row, ← perp_span_row, h]
  obtain ⟨e, he⟩ := LinearMap.exists_equiv_comp_eq A.mulVecLin.surjective_rangeRestrict
    R.mulVecLin.surjective_rangeRestrict (by simpa using ker)
  obtain ⟨g, hg⟩ := exists_linearEquiv_restrict_eq e
  obtain ⟨P, hP⟩ := ((Module.End.isUnit_iff (g : (ι → K) →ₗ[K] ι → K)).2 g.bijective).map LinearMap.toMatrixAlgEquiv'
  refine ⟨P, mulVec_injective (funext fun y => ?_)⟩
  change (P.1 * A) *ᵥ y = R *ᵥ y
  rw [← mulVec_mulVec, hP]
  exact (LinearMap.toMatrix'_mulVec ..).trans ((hg ⟨_, y, rfl⟩).symm.trans (congrArg Subtype.val (he y)))

/-- `GL` acts transitively on the matrices with independent rows. -/
theorem exists_mul_GL [Fintype ι] [Fintype κ] [DecidableEq κ] {A' : Matrix ι κ K} (h : LinearIndependent K A.row)
    (h' : LinearIndependent K A'.row) : ∃ T : GL κ K, A * T.1 = A' := by
  obtain ⟨P, e : P.1 * Aᵀ = A'ᵀ⟩ := rowEquivalent_of_span_eq (A := Aᵀ) (R := A'ᵀ)
    ((span_row_eq_top_iff.2 h').trans (span_row_eq_top_iff.2 h).symm)
  obtain ⟨T, hT⟩ := (isUnit_transpose P.1).2 P.isUnit
  exact ⟨T, by rw [hT, ← transpose_transpose A, ← transpose_mul, e, transpose_transpose]⟩

/-- Linearly independent vectors are the first columns of an invertible matrix. -/
theorem exists_isUnit_col {g δ : ℕ} {x : Fin g → Fin δ → K} (hx : LinearIndependent K x) :
    ∃ (h : g ≤ δ) (γ : Matrix (Fin δ) (Fin δ) K), IsUnit γ ∧ ∀ r, γ.col (r.castLE h) = x r := by
  have hg : g ≤ δ := by simpa using hx.fintype_card_le_finrank
  obtain ⟨T, hT⟩ := exists_mul_GL (A := (1 : Matrix (Fin δ) (Fin δ) K).submatrix (Fin.castLE hg) id) (A' := of x)
    ((linearIndependent_rows_iff_isUnit.2 isUnit_one).comp _ (Fin.castLE_injective hg)) hx
  refine ⟨hg, T.1ᵀ, (isUnit_transpose _).2 T.isUnit, fun r => funext fun j => ?_⟩
  simpa [mul_apply, one_apply] using congrFun₂ hT r j

end Matrix
