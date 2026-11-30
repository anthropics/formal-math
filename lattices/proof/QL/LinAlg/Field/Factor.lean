/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import QL.Tactic.Small
import QL.LinAlg.Field.Rank
import QL.LinAlg.Field.Perp

/-! # Matrices with a given range; generalized inverses; matrices that factor through a matrix -/

public section

namespace QL

open Matrix Module

variable {K ι : Type*} [Field K] [Fintype ι]

/-- A matrix whose columns are some basis of `S`, over any field; `basisOf` is the canonical one that encodes `S`, and
`kerRows` the one that elimination computes. -/
@[expose] noncomputable def subMat (S : Submodule K (ι → K)) : Matrix ι (Fin (finrank K S)) K :=
  LinearMap.toMatrix' (S.subtype ∘ₗ (finBasis K S).equivFun.symm.toLinearMap)

theorem subMat_injective (S : Submodule K (ι → K)) : Function.Injective (subMat S).mulVec := fun x y h => by
  simpa [subMat, -Basis.equivFun_symm_apply] using h

theorem range_subMat (S : Submodule K (ι → K)) : LinearMap.range (subMat S).mulVecLin = S := by
  rw [subMat, ← toLin'_apply', toLin'_toMatrix', LinearMap.range_comp, LinearEquiv.range, Submodule.map_top,
    Submodule.range_subtype]

end QL

open Matrix

variable {K L ι κ σ : Type*} [Field K] [Field L] [Fintype ι]

/-- Every subspace is the image of a projection. -/
theorem Submodule.exists_matrix_proj (W : Submodule K (ι → K)) :
    ∃ P : Matrix ι ι K, LinearMap.IsProj W P.mulVecLin := by
  classical
  obtain ⟨T, hT⟩ := W.exists_isCompl
  refine ⟨LinearMap.toMatrix' (W.projection T hT), ?_⟩
  rw [← toLin'_apply', toLin'_toMatrix']
  exact ⟨projection_apply_mem hT, fun x hx => projection_apply_left hT ⟨x, hx⟩⟩

namespace Matrix

variable [Fintype κ]

theorem surjective_transpose_mulVec {A : Matrix ι κ K} (hA : Function.Injective A.mulVec) :
    Function.Surjective Aᵀ.mulVec :=
  mulVec_surjective_iff.2 (mulVec_injective_iff.1 hA)

/-- Every matrix over a field has a generalized inverse. -/
theorem exists_mul_mul_eq_self (B : Matrix κ ι K) : ∃ D : Matrix ι κ K, B * D * B = B := by
  classical
  obtain ⟨P, hP⟩ := (LinearMap.range B.mulVecLin).exists_matrix_proj
  obtain ⟨D, rfl⟩ := exists_mul_eq_of_col_mem (A := B) (B := P) fun j => by simpa using hP.map_mem (Pi.single j 1)
  exact ⟨D, ext_iff_mulVec.2 fun x => (mulVec_mulVec ..).symm.trans (hP.map_id _ ⟨x, rfl⟩)⟩

/-- A matrix that vanishes on `ker B` factors through `B`. -/
theorem exists_mul_eq_of_ker_le {B : Matrix κ ι K} {B' : Matrix σ ι K}
    (h : LinearMap.ker B.mulVecLin ≤ LinearMap.ker B'.mulVecLin) : ∃ A, A * B = B' :=
  span_row_le_iff.1 (ker_le_ker_iff.1 h)

variable [Fintype σ] {B : Matrix κ ι K} {A : Matrix ι σ K}

/-- If `ker B ⊆ range A`, then `1 = A C + D B`. -/
theorem exists_mul_add_mul_eq_one [DecidableEq ι] (h : LinearMap.ker B.mulVecLin ≤ LinearMap.range A.mulVecLin) :
    ∃ (C : Matrix σ ι K) (D : Matrix ι κ K), A * C + D * B = 1 := by
  obtain ⟨D, hD⟩ := exists_mul_mul_eq_self B
  have killed : B * (1 - D * B) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hD, sub_self]
  obtain ⟨C, hC⟩ := exists_mul_eq_of_col_mem (B := 1 - D * B) fun j =>
    h (x := (1 - D * B).col j) (congrFun (congrArg col killed) j)
  exact ⟨C, D, eq_sub_iff_add_eq.1 hC⟩

/-- `ker B ⊆ range A` holds over every larger field. -/
theorem exists_eq_map_mulVec {v : K →+* L} (h : LinearMap.ker B.mulVecLin ≤ LinearMap.range A.mulVecLin) {z : ι → L}
    (hz : B.map v *ᵥ z = 0) : ∃ k, A.map v *ᵥ k = z := by
  classical
  obtain ⟨C, D, e⟩ := exists_mul_add_mul_eq_one h
  have := congrArg (fun N : Matrix ι ι K => N.map v *ᵥ z) e
  simp only [Matrix.map_add _ (map_add _), add_mulVec, Matrix.map_mul, ← mulVec_mulVec, hz] at this
  exact ⟨C.map v *ᵥ z, by simpa using this⟩

end Matrix
