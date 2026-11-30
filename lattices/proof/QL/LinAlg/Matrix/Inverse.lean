/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import QL.Tactic.Small

/-! # The inverse of a matrix: applied to vectors, of an image, of a multiple -/

public section

namespace Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] (A : Matrix ι ι R) (h : IsUnit A.det) (x : ι → R)
include h

theorem mulVec_inv_cancel : A *ᵥ A⁻¹ *ᵥ x = x := by rw [mulVec_mulVec, mul_nonsing_inv A h, one_mulVec]

theorem inv_mulVec_cancel : A⁻¹ *ᵥ A *ᵥ x = x := by rw [mulVec_mulVec, nonsing_inv_mul A h, one_mulVec]

theorem vecMul_inv_cancel : x ᵥ* A ᵥ* A⁻¹ = x := by rw [vecMul_vecMul, mul_nonsing_inv A h, vecMul_one]

theorem inv_vecMul_cancel : x ᵥ* A⁻¹ ᵥ* A = x := by rw [vecMul_vecMul, nonsing_inv_mul A h, vecMul_one]

omit h

theorem mulVec_injective_of_mul_eq_one {κ : Type*} [Fintype κ] {A : Matrix κ ι R} {L : Matrix ι κ R} (h : L * A = 1) :
    Function.Injective A.mulVec :=
  Function.LeftInverse.injective (g := L.mulVec) fun x => by rw [mulVec_mulVec, h, one_mulVec]

theorem linearIndependent_col_of_mul_eq_one {κ : Type*} [Fintype κ] {A : Matrix κ ι R} {L : Matrix ι κ R}
    (h : L * A = 1) : LinearIndependent R A.col := mulVec_injective_iff.1 (mulVec_injective_of_mul_eq_one h)

/-- A homomorphism into matrices that reflects units carries `Ring.inverse` to the inverse matrix. -/
theorem map_ringInverse {A F : Type*} [Ring A] [FunLike F A (Matrix ι ι R)] [MonoidWithZeroHomClass F A (Matrix ι ι R)]
    (f : F) {a : A} (reflects : IsUnit (f a) → IsUnit a) : f (Ring.inverse a) = (f a)⁻¹ := by
  by_cases unit : IsUnit a
  · exact (inv_eq_left_inv (by rw [← map_mul, Ring.inverse_mul_cancel _ unit, map_one])).symm
  · rw [Ring.inverse_non_unit _ unit, map_zero, nonsing_inv_eq_ringInverse, Ring.inverse_non_unit _ (mt reflects unit)]

/-- Mathlib's `inv_smul'` over a field, without the hypothesis that `A` is invertible. -/
theorem inv_smul_of_ne {K : Type*} [Field K] {t : K} (ht : t ≠ 0) (A : Matrix ι ι K) : (t • A)⁻¹ = t⁻¹ • A⁻¹ := by
  by_cases h : IsUnit A.det
  · exact inv_smul' A (Units.mk0 t ht) h
  · rw [nonsing_inv_apply_not_isUnit A h, smul_zero, nonsing_inv_apply_not_isUnit]
    rw [det_smul, isUnit_iff_ne_zero] at *
    simpa [ht] using h

end Matrix
