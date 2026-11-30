/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Ldl
import QL.LinAlg.Matrix.Inverse
import QL.LinAlg.Span.Triangular

/-! # Gram-Schmidt data of positive definite matrices -/

public section

namespace QL

open Matrix

variable {n : ℕ} {F : Type*} [Field F] [LinearOrder F] [StarRing F] [TrivialStar F]

/-- The exact test of positive definiteness: symmetric with positive Gram-Schmidt norms. -/
theorem posDef_of_gsSq_pos [IsStrictOrderedRing F] {G : Matrix (Fin n) (Fin n) F} (hG : G.IsSymm)
    (h : ∀ i, 0 < gsSq G i) : G.PosDef := by
  refine posDef_iff_quad.2 ⟨hG, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (mt (eq_zero_of_mulVec_eq_zero ((det_ldlU G).trans_ne one_ne_zero)) hx)
  rw [eq_ldlU hG fun i => (h i).ne', quad_ldl]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (h j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (h i) (sq_pos_of_ne_zero (ldlU_mulVec G x i ▸ hi))⟩

section
variable {G : Matrix (Fin n) (Fin n) F} (hG : G.PosDef)
include hG

/-- The norm in Gram-Schmidt coordinates: `‖x‖² = ∑ᵢ ‖β̃ᵢ‖² (xᵢ - cᵢ(x))²`. -/
theorem quad_eq_sum_gsSq (x : Fin n → F) : quad G x = ∑ i, gsSq G i * (x i - gsCenter G x i) ^ 2 := by
  rw [← quad_ldl, ← eq_ldlU hG.isSymm (gsSq_ne_zero hG)]

/-- The dual form of `quad_eq_sum_gsSq`: `‖y‖² = ∑ᵢ ⟨y, β̃ᵢ⟩² / ‖β̃ᵢ‖²` for the dual norm. -/
theorem quad_inv_eq_sum (y : Fin n → F) : quad G⁻¹ y = ∑ i, gsDual G y i ^ 2 / gsSq G i := by
  have hy : G *ᵥ (G⁻¹ *ᵥ y) = y := by rw [mulVec_inv_cancel G hG.isUnit_det]
  rw [← quad_inv_mulVec_self hG, quad_eq_sum_gsSq hG]
  refine Finset.sum_congr rfl fun i _ => ?_
  grind [gsDual_mulVec hG.isSymm (gsSq_ne_zero hG) (G⁻¹ *ᵥ y) i, gsSq_ne_zero hG i]

variable [IsStrictOrderedRing F]

/-- A vector is at least as long as each of its components along the Gram-Schmidt vectors. -/
theorem gsSq_mul_sub_sq_le_quad (x : Fin n → F) (i : Fin n) :
    gsSq G i * (x i - gsCenter G x i) ^ 2 ≤ quad G x :=
  (Finset.single_le_sum (fun j _ => mul_nonneg (gsSq_pos hG j).le (sq_nonneg (x j - gsCenter G x j)))
    (Finset.mem_univ i)).trans_eq (quad_eq_sum_gsSq hG x).symm

/-- The component in the place of the last coordinate. -/
theorem gsSq_mul_sq_le_quad {x : Fin n → F} {i : Fin n} (last : ∀ j, i < j → x j = 0) :
    gsSq G i * x i ^ 2 ≤ quad G x := by
  simpa [gsCenter_eq_zero last] using gsSq_mul_sub_sq_le_quad hG x i

/-- A Gram-Schmidt vector is not longer than its basis vector. -/
theorem gsSq_le_diag (i : Fin n) : gsSq G i ≤ G i i := by
  simpa [quad_apply] using gsSq_mul_sq_le_quad hG (x := Pi.single i 1) fun j hj => Pi.single_eq_of_ne hj.ne' _

/-- The component of a basis vector along an earlier Gram-Schmidt vector is not longer than the basis vector. -/
theorem gsMu_sq_mul_gsSq_le {i j : Fin n} (lt : i < j) : gsMu G j i ^ 2 * gsSq G i ≤ G j j := by
  simpa [quad_apply, gsCenter, Pi.single_apply, lt.ne, mul_comm] using gsSq_mul_sub_sq_le_quad hG (Pi.single j 1) i

/-- [LLL82, (1.13)]: a lattice vector is at least as long as the Gram-Schmidt vector in the place of its last nonzero
coordinate. -/
theorem gsSq_le_quad {z : Fin n → ℤ} {i : Fin n} (hi : z i ≠ 0) (last : ∀ k, i < k → z k = 0) :
    gsSq G i ≤ quad G (castVec (Int.castRingHom F) z) := by
  have mem := Submodule.sum_sub_last_mem (b := (Pi.single · (1 : F))) (z := castVec (Int.castRingHom F) z)
    (Finset.mem_univ i) fun k _ lt => by simp [last k lt]
  rw [← pi_eq_sum_univ'] at mem
  exact quad_gsCoef hG.isSymm i ▸
    (isGramSchmidt_gsCoef hG.isSymm (gsSq_ne_zero hG)).le_of_sub_zsmul_mem hG.isInner hi mem

end

end QL
