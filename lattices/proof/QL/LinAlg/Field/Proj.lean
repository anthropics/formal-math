/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Span.Rows
public import QL.LinAlg.Form.Dual
public import QL.LinAlg.Field.Perp
public import QL.LinAlg.Field.Greedy

/-! # The orthogonal projector of a subspace of `K^ι`, for formally real fields -/

public section

open Matrix Module

/-- The trace of a projection matrix is the dimension of its image. -/
theorem Matrix.trace_eq_finrank {K ι : Type*} [Field K] [Fintype ι] {P : Matrix ι ι K} {W : Submodule K (ι → K)}
    (h : LinearMap.IsProj W P.mulVecLin) : P.trace = finrank K W := by
  classical
  rw [← trace_toLin'_eq]
  exact h.trace

namespace QL

variable {K ι κ : Type} [Field K] [IsFormallyReal K] [Fintype ι] {W W' : Submodule K (ι → K)} {x : ι → K}

omit [IsFormallyReal K] in
theorem projOf_mulVec_eq_proj (W : Submodule K (ι → K)) (x) :
    projOf W *ᵥ x = LinearMap.BilinForm.proj (dotProductBilin K K) W x := by
  classical
  rw [projOf, LinearMap.toMatrix'_mulVec]

theorem isProj_projOf (W : Submodule K (ι → K)) : IsProj W (projOf W) := by
  classical
  refine ⟨(LinearMap.ext (projOf_mulVec_eq_proj W) : (projOf W).mulVecLin = _) ▸ isAnisotropic_dot.isProj_proj W,
    .ext fun i j => ?_⟩
  simpa [← projOf_mulVec_eq_proj] using isAnisotropic_dot.proj_symm (X := W) (Pi.single i 1) (Pi.single j 1)

theorem IsProj.projOf_eq {P : Matrix ι ι K} (h : IsProj W P) : projOf W = P := by
  refine ext_iff_mulVec.2 fun x => (projOf_mulVec_eq_proj W x).trans
    (isAnisotropic_dot.proj_eq_iff.2 ⟨h.map_mem x, fun y hy => ?_⟩)
  rw [dotProductBilin_apply_apply, ← vecMul_transpose, ← dotProduct_mulVec, h.symm, show P *ᵥ y = y from h.map_id y hy]
  rfl

/-- The matrix `Bᵀ (B Bᵀ)⁻¹ B`. -/
@[expose] noncomputable def rowProj [DecidableEq κ] [Fintype κ] (B : Matrix κ ι K) : Matrix ι ι K :=
  Bᵀ * (B * Bᵀ)⁻¹ * B

theorem projOf_span_of_linearIndependent [DecidableEq κ] [Fintype κ] {B : Matrix κ ι K}
    (h : LinearIndependent K B.row) : projOf (Submodule.span K (Set.range B.row)) = rowProj B := by
  refine ext_iff_mulVec.2 fun x => ?_
  rw [projOf_mulVec_eq_proj, ← isAnisotropic_dot.sum_coords h, rowProj, ← mulVec_mulVec, ← mulVec_mulVec,
    mulVec_transpose, vecMul_eq_sum]
  rfl

/-- The projector onto the row space, from the rows that are not in the span of the earlier ones. -/
theorem projOf_span [DecidableEq κ] [Enumeration κ] (B : Matrix κ ι K) :
    projOf (Submodule.span K (Set.range B.row)) = rowProj (B.submatrix (↑) id : Matrix (indepRows K B.row) ι K) := by
  rw [← span_indepRows, Set.image_eq_range]
  exact projOf_span_of_linearIndependent (linearIndepOn_indepRows B.row)

theorem transpose_projOf (W : Submodule K (ι → K)) : (projOf W)ᵀ = projOf W := (isProj_projOf W).symm

theorem projOf_mulVec_mem (W : Submodule K (ι → K)) (x : ι → K) : projOf W *ᵥ x ∈ W := (isProj_projOf W).map_mem x

theorem projOf_mulVec (hx : x ∈ W) : projOf W *ᵥ x = x := (isProj_projOf W).map_id x hx

theorem mem_iff_projOf : x ∈ W ↔ projOf W *ᵥ x = x := (isProj_projOf W).mem_iff_map_id

theorem projOf_col_mem (W : Submodule K (ι → K)) (j : ι) : (projOf W).col j ∈ W := by
  classical exact mulVec_single_one (projOf W) j ▸ projOf_mulVec_mem W _

theorem trace_projOf (W : Submodule K (ι → K)) : (projOf W).trace = finrank K W :=
  trace_eq_finrank (isProj_projOf W).toIsProj

theorem mul_projOf_eq_iff {A B : Matrix κ ι K} : A * projOf W = B * projOf W ↔ ∀ x ∈ W, A *ᵥ x = B *ᵥ x := by
  simp only [ext_iff_mulVec, ← mulVec_mulVec]
  exact ⟨fun h x hx => by simpa only [projOf_mulVec hx] using h x, fun h x => h _ (projOf_mulVec_mem W x)⟩

theorem projOf_mul_eq_iff [Fintype κ] {A : Matrix ι κ K} : projOf W * A = A ↔ ∀ x, A *ᵥ x ∈ W := by
  simp only [ext_iff_mulVec, ← mulVec_mulVec, mem_iff_projOf]

theorem range_projOf (W : Submodule K (ι → K)) : LinearMap.range (projOf W).mulVecLin = W :=
  (isProj_projOf W).range

theorem span_projOf (W : Submodule K (ι → K)) : Submodule.span K (Set.range (projOf W).row) = W := by
  rw [← transpose_projOf, row_transpose, ← range_mulVecLin, range_projOf]

theorem projOf_injective : Function.Injective (projOf : Submodule K (ι → K) → _) :=
  fun W W' h => (isProj_projOf W).submodule_unique (h ▸ (isProj_projOf W').toIsProj)

theorem le_iff_projOf : W ≤ W' ↔ projOf W' * projOf W = projOf W := by
  rw [projOf_mul_eq_iff, ← range_projOf W, LinearMap.range_le_iff_comap, range_projOf, Submodule.eq_top_iff']
  rfl

theorem projOf_mul_self (W : Submodule K (ι → K)) : projOf W * projOf W = projOf W := le_iff_projOf.1 le_rfl

theorem projOf_bot : projOf (⊥ : Submodule K (ι → K)) = 0 :=
  IsProj.projOf_eq ⟨⟨by simp, by simp +contextual⟩, isSymm_zero⟩

theorem projOf_top [DecidableEq ι] : projOf (⊤ : Submodule K (ι → K)) = 1 :=
  IsProj.projOf_eq ⟨⟨by simp, by simp⟩, isSymm_one⟩

theorem le_ker_iff_projOf {A : Matrix κ ι K} : W ≤ LinearMap.ker A.mulVecLin ↔ A * projOf W = 0 := by
  rw [← Matrix.zero_mul (projOf W), mul_projOf_eq_iff]
  simp [SetLike.le_def]

theorem ker_projOf (W : Submodule K (ι → K)) : LinearMap.ker (projOf W).mulVecLin = W.perp := by
  rw [← Submodule.perp_span_row, span_projOf]

theorem map_eq_range_mul_projOf (A : Matrix κ ι K) (W : Submodule K (ι → K)) :
    W.map A.mulVecLin = LinearMap.range (A * projOf W).mulVecLin := by
  rw [mulVecLin_mul, LinearMap.range_comp, range_projOf]

variable [DecidableEq ι]

theorem projOf_perp (W : Submodule K (ι → K)) : projOf W.perp = 1 - projOf W :=
  ext_iff_mulVec.2 fun x => by
    rw [sub_mulVec, one_mulVec, projOf_mulVec_eq_proj, projOf_mulVec_eq_proj, Submodule.perp,
      isAnisotropic_dot.proj_orthogonal]

theorem projOf_ker (A : Matrix κ ι K) :
    projOf (LinearMap.ker A.mulVecLin) = 1 - projOf (Submodule.span K (Set.range A.row)) := by
  rw [← Submodule.perp_span_row, projOf_perp]

theorem projOf_ker_projOf (W : Submodule K (ι → K)) :
    projOf (LinearMap.ker (projOf W).mulVecLin) = 1 - projOf W := by
  rw [ker_projOf, projOf_perp]

theorem ker_one_sub_projOf (W : Submodule K (ι → K)) : LinearMap.ker (1 - projOf W).mulVecLin = W := by
  ext x
  rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero, eq_comm, mem_iff_projOf]

theorem ker_fromRows_one_sub_projOf (W W' : Submodule K (ι → K)) :
    LinearMap.ker (fromRows (1 - projOf W) (1 - projOf W')).mulVecLin = W ⊓ W' := by
  rw [ker_fromRows, ker_one_sub_projOf, ker_one_sub_projOf]

end QL
