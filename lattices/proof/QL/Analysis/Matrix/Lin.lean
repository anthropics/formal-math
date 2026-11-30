/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Euclid.Length
import QL.LinAlg.Euclid.Norm
import QL.LinAlg.Matrix.Inverse
public import QLStatement.Base.Math.RealMatrix

/-! # Real matrices as maps of Euclidean spaces -/

public section

namespace Matrix

open QL WithLp EuclideanSpace

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ]

variable (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ)

section
omit [Fintype ι]

theorem lin_apply : lin A x = toLp 2 (A *ᵥ x.ofLp) := rfl

theorem lin_mul [DecidableEq μ] (B : Matrix κ μ ℝ) (x : EuclideanSpace ℝ μ) : lin (A * B) x = lin A (lin B x) := by simp

theorem lin_comp [DecidableEq μ] (B : Matrix κ μ ℝ) : lin A ∘ₗ lin B = lin (A * B) :=
  LinearMap.ext fun x => (lin_mul A B x).symm

theorem lin_one : lin (1 : Matrix κ κ ℝ) x = x := by simp

theorem lin_single (j : κ) : lin A (EuclideanSpace.single j 1) = toLp 2 (A.col j) := by ext; simp [lin_apply]

theorem lin_ext {A B : Matrix ι κ ℝ} (h : ∀ x, lin A x = lin B x) : A = B := toEuclideanLin.injective (LinearMap.ext h)

end

theorem adjoint_lin [DecidableEq ι] : (lin A).adjoint = lin Aᵀ := (toEuclideanLin_conjTranspose_eq_adjoint A).symm

theorem inner_lin [DecidableEq ι] (y : EuclideanSpace ℝ ι) : inner ℝ (lin A x) y = inner ℝ x (lin Aᵀ y) := by
  rw [← adjoint_lin, LinearMap.adjoint_inner_right]

theorem det_lin (C : Matrix κ κ ℝ) : (lin C).det = C.det := by
  rw [lin, toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

theorem norm_lin_sq : ‖lin A x‖ ^ 2 = quad (Aᵀ * A) x.ofLp := norm₂_mulVec_sq A x

theorem quad_eq_inner (C : Matrix κ κ ℝ) : quad C x = inner ℝ x (lin C x) := (inner_eq_dot x (lin C x)).symm

theorem norm_lin_of_orth {O : Matrix ι κ ℝ} (hO : Oᵀ * O = 1) (x) : ‖lin O x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_lin_sq, hO, norm_sq_eq_dot, quad_one]

variable {A : Matrix κ κ ℝ} (hA : IsUnit A.det)
include hA

theorem lin_inv_lin : lin A⁻¹ (lin A x) = x := congrArg (toLp 2) (inv_mulVec_cancel A hA x)

theorem lin_lin_inv : lin A (lin A⁻¹ x) = x := congrArg (toLp 2) (mulVec_inv_cancel A hA x)

theorem lin_injective : Function.Injective (lin A) := Function.LeftInverse.injective (lin_inv_lin · hA)

theorem lin_surjective : Function.Surjective (lin A) := Function.RightInverse.surjective (lin_lin_inv · hA)

end Matrix
