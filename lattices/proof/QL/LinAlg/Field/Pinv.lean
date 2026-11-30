/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Field.Proj
public import QLStatement.Base.Tasks.Basic

/-! # The pseudo-inverse and linear systems, over formally real fields -/

public section

namespace QL

open Matrix

variable {K ι κ : Type} [Field K] [IsFormallyReal K] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The matrix that `pinv` inverts is regular: it is `Cᵀ C`, where `C` has the rows of `A` and of the projector onto
the kernel of `A`, and no vector but zero lies in the kernel and is orthogonal to it. -/
private theorem det_ne_zero (A : Matrix κ ι K) : (Aᵀ * A + projOf (LinearMap.ker A.mulVecLin)).det ≠ 0 := by
  set P := projOf (LinearMap.ker A.mulVecLin)
  have gram : Aᵀ * A + P = (fromRows A P)ᵀ * (fromRows A P)ᵀᵀ := by
    rw [transpose_transpose, transpose_fromRows, fromCols_mul_fromRows, transpose_projOf, projOf_mul_self]
  rw [gram, det_mul_transpose_ne_zero, row_transpose, ← mulVec_injective_iff, ← coe_mulVecLin, ← LinearMap.ker_eq_bot,
    ker_fromRows, eq_bot_iff]
  exact fun x hx => (projOf_mulVec hx.1).symm.trans hx.2

theorem pinv_mul (A : Matrix κ ι K) : pinv A * A = projOf (Submodule.span K (Set.range A.row)) := by
  have factor : (Aᵀ * A + projOf (LinearMap.ker A.mulVecLin)) * (1 - projOf (LinearMap.ker A.mulVecLin)) = Aᵀ * A := by
    rw [Matrix.mul_sub, Matrix.add_mul _ _ (projOf _), Matrix.mul_assoc _ A, le_ker_iff_projOf.1 le_rfl,
      projOf_mul_self]
    simp
  rw [pinv, Matrix.mul_assoc, ← congrArg (_ * ·) factor, nonsing_inv_mul_cancel_left _ _ (det_ne_zero A).isUnit,
    projOf_ker, sub_sub_cancel]

theorem mul_pinv_mul (A : Matrix κ ι K) : A * pinv A * A = A := by
  have killed := (le_ker_iff_projOf (A := A)).1 le_rfl
  rw [projOf_ker, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at killed
  rw [Matrix.mul_assoc, pinv_mul, ← killed]

theorem mulVec_solve {A : Matrix κ ι K} {b : κ → K} (h : ∃ x, A *ᵥ x = b) : A *ᵥ solve A b = b := by
  obtain ⟨x, rfl⟩ := h
  rw [solve, mulVec_mulVec, mulVec_mulVec, mul_pinv_mul]

theorem solve_mulVec {A : Matrix κ ι K} (h : Function.Injective A.mulVec) (x : ι → K) : solve A (A *ᵥ x) = x :=
  h (mulVec_solve ⟨x, rfl⟩)

theorem pinv_mul_eq_one {A : Matrix κ ι K} (h : Function.Injective A.mulVec) : pinv A * A = 1 :=
  ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, one_mulVec]; exact solve_mulVec h x

theorem mul_pinv_eq_one [DecidableEq κ] {A : Matrix κ ι K} (h : Function.Surjective A.mulVec) : A * pinv A = 1 :=
  ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, one_mulVec]; exact mulVec_solve (h x)

end QL
