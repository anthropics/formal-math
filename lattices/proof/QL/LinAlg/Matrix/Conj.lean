/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import QL.Tactic.Small

/-! # The matrices `U G Uᵀ`, in general and for `U` with orthonormal columns -/

public section

namespace Matrix

variable {R ι κ : Type*} [CommRing R] [Fintype ι]

theorem IsSymm.conj {A : Matrix ι ι R} (h : A.IsSymm) (E : Matrix κ ι R) : (E * A * Eᵀ).IsSymm := by
  simp [IsSymm, h.eq, Matrix.mul_assoc]

section
variable [DecidableEq ι]

theorem det_conj_transpose (U G : Matrix ι ι R) : (U * G * Uᵀ).det = U.det ^ 2 * G.det := by
  rw [det_mul, det_mul, det_transpose]
  ring

/-- The Gram determinant after a change of the rows. -/
theorem det_mul_mul_transpose [Fintype κ] (U : Matrix ι ι R) (T : Matrix ι κ R) :
    (U * T * (U * T)ᵀ).det = U.det ^ 2 * (T * Tᵀ).det := by
  simp only [← det_conj_transpose, transpose_mul, Matrix.mul_assoc]

end

variable [DecidableEq κ] {O : Matrix ι κ R} (hO : Oᵀ * O = 1)
include hO

theorem col_dotProduct_col (a b : κ) : O.col a ⬝ᵥ O.col b = if a = b then 1 else 0 := congrFun₂ hO a b

theorem col_dotProduct_self (a : κ) : O.col a ⬝ᵥ O.col a = 1 := by simp [col_dotProduct_col hO]

variable [Fintype κ] (D D' : Matrix κ κ R)

theorem mulVec_dotProduct_mulVec (x y : κ → R) : (O *ᵥ x) ⬝ᵥ (O *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, vecMul_mulVec, hO, vecMul_one]

theorem conj_mul_conj : O * D * Oᵀ * (O * D' * Oᵀ) = O * (D * D') * Oᵀ := by
  simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Oᵀ, hO, Matrix.one_mul]

theorem orth_mul_mul_cancel {μ : Type*} [Fintype μ] {P : Matrix μ κ R} (hP : Pᵀ * P = 1) :
    Oᵀ * (O * D * Pᵀ) * P = D := by
  simp only [← Matrix.mul_assoc, hO, Matrix.one_mul]; rw [Matrix.mul_assoc, hP, Matrix.mul_one]

theorem conj_conj : Oᵀ * (O * D * Oᵀ) * O = D := orth_mul_mul_cancel hO D hO

end Matrix
