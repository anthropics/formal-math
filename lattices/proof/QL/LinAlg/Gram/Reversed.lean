/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Definite
public import QL.LinAlg.Form.Dual
import QL.LinAlg.Echelon.Basic
import QL.LinAlg.Gram.Triangular

/-! # The Gram-Schmidt data of the reversed dual basis -/

public section

namespace QL

open Matrix

variable {n : ℕ} {K : Type*} [Field K] {G : Matrix (Fin n) (Fin n) K}

section
variable (symm : G.IsSymm) (ne : ∀ i, gsSq G i ≠ 0)
include symm ne

theorem inv_eq_ldlU : G⁻¹ = (ldlU G)⁻¹ * diagonal (fun i => (gsSq G i)⁻¹) * (ldlU G)⁻¹ᵀ := by
  have middle : (diagonal (gsSq G))⁻¹ = diagonal fun i => (gsSq G i)⁻¹ := inv_eq_right_inv (by simp [ne])
  rw [congrArg (·⁻¹) (eq_ldlU symm ne), Matrix.mul_inv_rev, Matrix.mul_inv_rev, middle, transpose_nonsing_inv,
    Matrix.mul_assoc]

/-- In the reverse order, the factors of `G⁻¹ = U⁻¹ D⁻¹ U⁻ᵀ` are those of its `LDLᵀ` decomposition. -/
private theorem dual_rev : (gsSq (G⁻¹.submatrix Fin.rev Fin.rev) = fun i => (gsSq G i.rev)⁻¹) ∧
    ldlU (G⁻¹.submatrix Fin.rev Fin.rev) = ((ldlU G)⁻¹.submatrix Fin.rev Fin.rev)ᵀ := by
  have lower : ((ldlU G)⁻¹.submatrix Fin.rev Fin.rev).IsLowerUnitriangular := by
    simpa only [transpose_nonsing_inv] using! (isLowerUnitriangular_ldlU G).inv.transpose_submatrix Fin.rev_strictAnti
  have inv_ne (i : Fin n) := inv_ne_zero (ne i.rev)
  have factors : G⁻¹.submatrix Fin.rev Fin.rev = (ldlU G)⁻¹.submatrix Fin.rev Fin.rev *
      diagonal (fun i => (gsSq G i.rev)⁻¹) * ((ldlU G)⁻¹.submatrix Fin.rev Fin.rev)ᵀ := by
    rw [inv_eq_ldlU symm ne, ← submatrix_mul_equiv _ _ _ Fin.revPerm, ← submatrix_mul_equiv _ _ _ Fin.revPerm,
      submatrix_diagonal_equiv]
    rfl
  exact factors ▸ ⟨gsSq_ldl lower inv_ne, ldlU_ldl lower inv_ne⟩

/-- The reversed dual basis has the Gram-Schmidt norms `1/β_r, …, 1/β_1`. -/
theorem gsSq_dual_rev (i : Fin n) : gsSq (G⁻¹.submatrix Fin.rev Fin.rev) i = (gsSq G i.rev)⁻¹ :=
  congrFun (dual_rev symm ne).1 i

theorem ldlU_dual_rev : ldlU (G⁻¹.submatrix Fin.rev Fin.rev) = ((ldlU G)⁻¹.submatrix Fin.rev Fin.rev)ᵀ :=
  (dual_rev symm ne).2

end

/-- A nonzero vector of the dual lattice has norm at least `1 / ‖b_j*‖`, for its first nonzero coordinate `j`. -/
theorem exists_inv_gsSq_le_quad_inv [LinearOrder K] [IsStrictOrderedRing K] [StarRing K] [TrivialStar K]
    (hG : G.PosDef) {z : Fin n → ℤ} (hz : z ≠ 0) : ∃ j, (gsSq G j)⁻¹ ≤ quad G⁻¹ (castVec (Int.castRingHom K) z) := by
  obtain ⟨j, first, ne⟩ := exists_leadsAt hz
  have bound := gsSq_le_quad (hG.inv.submatrix Fin.rev_injective) (z := z ∘ Fin.rev) (i := j.rev) (by simpa)
    fun k lt => first _ (Fin.rev_lt_iff.1 lt)
  rw [gsSq_dual_rev hG.isSymm (gsSq_ne_zero hG), Fin.rev_rev] at bound
  exact ⟨j, bound.trans_eq (quad_submatrix_equiv Fin.revPerm G⁻¹ (castVec (Int.castRingHom K) z))⟩

end QL

open QL Matrix in
/-- The Gram-Schmidt vectors of the dual family in the reverse order. -/
theorem LinearMap.BilinForm.gramSchmidt_dualFamily_rev {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hB : IsAnisotropic B) {r : ℕ} {v : Fin r → V} (hv : LinearIndependent K v)
    (i : Fin r) : B.gramSchmidt (B.dualFamily v ∘ Fin.rev) i = (gsSq (gramOn B v) i.rev)⁻¹ • B.gramSchmidt v i.rev := by
  have symm : (gramOn B v).IsSymm := .ext fun _ _ => hB.symm ..
  have ne := gsSq_gramOn_ne_zero hB hv
  have gram : gramOn B (B.dualFamily v ∘ Fin.rev) = (gramOn B v)⁻¹.submatrix Fin.rev Fin.rev :=
    gramOn_dualFamily (hB.isUnit_gramOn hv) hB.symm ▸ rfl
  have inverse :
      ((ldlU (gramOn B v))⁻¹.submatrix Fin.rev Fin.rev)ᵀ⁻¹ᵀ = (ldlU (gramOn B v)).submatrix Fin.rev Fin.rev := by
    rw [← transpose_nonsing_inv, transpose_transpose]
    exact (inv_submatrix_equiv _ Fin.revPerm Fin.revPerm).trans (by rw [nonsing_inv_nonsing_inv _ (by simp)]; rfl)
  have product : ldlU (gramOn B v) * (gramOn B v)⁻¹ =
      diagonal (fun i => (gsSq (gramOn B v) i)⁻¹) * (ldlU (gramOn B v))⁻¹ᵀ := by
    rw [congrArg (_ * ·) (inv_eq_ldlU symm ne), Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ (by simp)]
  calc _ = (ldlU (gramOn B v)).comb (B.dualFamily v) i.rev := by
        rw [gramSchmidt_eq_comb hB.symm, gram, ldlU_dual_rev symm ne, inverse]
        exact Equiv.sum_comp Fin.revPerm fun l => ldlU (gramOn B v) i.rev l • B.dualFamily v l
    _ = _ := by
        rw [dualFamily_eq_comb, ← mul_comb, product, mul_comb, ← gramSchmidt_eq_comb hB.symm]
        simp [comb_apply, diagonal_apply]
