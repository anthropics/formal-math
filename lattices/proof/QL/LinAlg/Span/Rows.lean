/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Span.Comb
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # The rows and the columns of a matrix as families of vectors -/

public section

namespace Matrix

open Submodule

variable {R ι κ μ : Type*}

/-- A submodule that contains the columns of a matrix contains its image. -/
theorem mulVec_mem_of_col [CommSemiring R] [Fintype κ] {A : Matrix ι κ R} {W : Submodule R (ι → R)}
    (h : ∀ j, A.col j ∈ W) (x : κ → R) : A *ᵥ x ∈ W :=
  (A.range_mulVecLin.trans_le (span_le.2 (Set.range_subset_iff.2 h))) ⟨x, rfl⟩

/-- A matrix whose columns lie in the image of `A` is a right multiple of `A`. -/
theorem exists_mul_eq_of_col_mem [CommSemiring R] [Fintype κ] {A : Matrix ι κ R} {B : Matrix ι μ R}
    (h : ∀ j, B.col j ∈ LinearMap.range A.mulVecLin) : ∃ W : Matrix κ μ R, A * W = B := by
  choose w hw using h
  exact ⟨(of w)ᵀ, Matrix.ext fun i j => congrFun (hw j) i⟩

theorem ker_fromRows [CommSemiring R] [Fintype ι] (A : Matrix κ ι R) (B : Matrix μ ι R) :
    LinearMap.ker (A.fromRows B).mulVecLin = LinearMap.ker A.mulVecLin ⊓ LinearMap.ker B.mulVecLin := by
  ext
  simp [fromRows_mulVec, funext_iff]

variable [CommRing R]

theorem not_linearIndependent_row_iff [Fintype ι] {A : Matrix ι κ R} :
    ¬LinearIndependent R A.row ↔ ∃ x ≠ 0, x ᵥ* A = 0 := by
  simp [← vecMul_injective_iff, ← coe_vecMulLinear, injective_iff_map_eq_zero, and_comm]

theorem not_linearIndependent_col_iff [Fintype κ] {A : Matrix ι κ R} :
    ¬LinearIndependent R A.col ↔ ∃ x ≠ 0, A *ᵥ x = 0 := by
  simp only [← vecMul_transpose]
  exact not_linearIndependent_row_iff

variable [Fintype ι] {A : Matrix ι κ R}

theorem mem_span_row {x : κ → R} : x ∈ span R (Set.range A.row) ↔ ∃ z, z ᵥ* A = x := by
  rw [← range_vecMulLinear]
  rfl

/-- The rows of `B` lie in the row space of `A` if and only if `B` is a left multiple of `A`. -/
theorem span_row_le_iff {B : Matrix μ κ R} :
    span R (Set.range B.row) ≤ span R (Set.range A.row) ↔ ∃ W : Matrix μ ι R, W * A = B := by
  simp only [span_le_span_iff_comb, comb_row]
  rfl

theorem span_row_mul_le (U : Matrix μ ι R) (A : Matrix ι κ R) :
    span R (Set.range (U * A).row) ≤ span R (Set.range A.row) := span_row_le_iff.2 ⟨U, rfl⟩

theorem linearIndependent_row_mul [Fintype μ] {U : Matrix μ ι R} (hU : LinearIndependent R U.row)
    (hA : LinearIndependent R A.row) : LinearIndependent R (U * A).row :=
  comb_row U A ▸ linearIndependent_comb hU hA

theorem mul_right_cancel_of_linearIndependent (hA : LinearIndependent R A.row) {U V : Matrix μ ι R}
    (h : U * A = V * A) : U = V :=
  comb_left_injective hA ((comb_row ..).trans (h.trans (comb_row ..).symm))

variable [DecidableEq ι]

/-- Two bases of one module differ by an invertible matrix. -/
theorem exists_isUnit_mul_eq {B : Matrix ι κ R} (hB : LinearIndependent R B.row)
    (h : span R (Set.range B.row) = span R (Set.range A.row)) : ∃ U : Matrix ι ι R, IsUnit U.det ∧ U * A = B :=
  (exists_isUnit_comb_eq hB h).imp fun U hU => ⟨hU.1, (comb_row U A).symm.trans hU.2⟩

variable {U : Matrix ι ι R} (hU : IsUnit U.det)
include hU

theorem span_row_mul_of_isUnit (A : Matrix ι κ R) : span R (Set.range (U * A).row) = span R (Set.range A.row) :=
  comb_row U A ▸ span_comb_of_isUnit hU _

theorem linearIndependent_row_mul_of_isUnit (hA : LinearIndependent R A.row) : LinearIndependent R (U * A).row :=
  comb_row U A ▸ linearIndependent_comb_of_isUnit hU hA

end Matrix
