/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Definite

/-! # Approximate square roots `diag(r) U` of `G = Uᵀ diag(gsSq G) U` -/

public section

namespace QL

open Matrix Finset

variable {n : ℕ} {K : Type*} [Field K] {G : Matrix (Fin n) (Fin n) K}

theorem quad_diagonal_mul_ldlU (G : Matrix (Fin n) (Fin n) K) (r x : Fin n → K) :
    quad ((diagonal r * ldlU G)ᵀ * (diagonal r * ldlU G)) x = ∑ i, r i ^ 2 * (x i - gsCenter G x i) ^ 2 := by
  rw [← quad_ldl, transpose_mul, diagonal_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc (diagonal r),
    diagonal_mul_diagonal, ← Matrix.mul_assoc]
  simp only [sq]

variable [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K] (hG : G.PosDef) {r : Fin n → K} {c : K}
include hG

theorem le_quad_diagonal_mul_ldlU (h : ∀ i, c * gsSq G i ≤ r i ^ 2) (x) :
    c * quad G x ≤ quad ((diagonal r * ldlU G)ᵀ * (diagonal r * ldlU G)) x := by
  rw [quad_diagonal_mul_ldlU, quad_eq_sum_gsSq hG, mul_sum]
  exact sum_le_sum fun i _ => (mul_assoc ..).ge.trans (mul_le_mul_of_nonneg_right (h i) (sq_nonneg _))

theorem quad_diagonal_mul_ldlU_le (h : ∀ i, r i ^ 2 ≤ c * gsSq G i) (x) :
    quad ((diagonal r * ldlU G)ᵀ * (diagonal r * ldlU G)) x ≤ c * quad G x := by
  rw [quad_diagonal_mul_ldlU, quad_eq_sum_gsSq hG, mul_sum]
  exact sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)).trans (mul_assoc ..).le

end QL
