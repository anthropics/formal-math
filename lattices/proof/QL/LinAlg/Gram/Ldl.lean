/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Gram.Vectors
import QL.LinAlg.Matrix.Inverse

/-! # The `LDLᵀ` decomposition of a symmetric matrix, from the Gram-Schmidt vectors of the unit vectors -/

public section

namespace QL

open Matrix LinearMap.BilinForm

variable {n : ℕ} {K : Type*} [Field K]

/-- The square is completed in the first coordinate. -/
theorem quad_cons {G : Matrix (Fin (n + 1)) (Fin (n + 1)) K} (hG : G.IsSymm) (h0 : G 0 0 ≠ 0) (x0 : K)
    (x : Fin n → K) :
    quad G (Fin.cons x0 x) = G 0 0 * (x0 - gsCenter G (Fin.cons 0 x) 0) ^ 2 + quad (schur G) x := by
  rw [← quad_submatrix_equiv (finSplit 1 n), quad_eq_add_quad_schurComplement (hG.submatrix _)
    (det_corner G ▸ h0.isUnit), ← schur_eq_schurComplement, gsCenter_zero]
  simp [quad_apply, regr, toBlocks₁₁, toBlocks₁₂, finSplit_inl, finSplit_inr, inv_subsingleton, mulVec, dotProduct,
    mul_apply, hG.apply 0, sq, div_eq_inv_mul, mul_comm, mul_left_comm]

variable {G : Matrix (Fin n) (Fin n) K} (hG : G.IsSymm)
include hG

theorem gsCoef_eq_gramSchmidt (i : Fin n) : gsCoef G i = G.bilin.gramSchmidt (Pi.single · 1) i := by
  rw [gramSchmidt_eq_sum hG.bilin_comm, gramOn_bilin_single, ← pi_eq_sum_univ']

theorem quad_gsCoef (i : Fin n) : quad G (gsCoef G i) = gsSq G i := by
  rw [gsCoef_eq_gramSchmidt hG, ← bilin_self, apply_gramSchmidt_self hG.bilin_comm, gramOn_bilin_single]

/-- `μ_ij = (b_i, b_j^*) / (b_j^*, b_j^*)` -/
theorem bilin_single_gsCoef {i j : Fin n} (lt : j < i) :
    G.bilin (Pi.single i 1) (gsCoef G j) / gsSq G j = gsMu G i j := by
  rw [← quad_gsCoef hG, gsCoef_eq_gramSchmidt hG]
  exact (apply_gramSchmidt_div hG.bilin_comm (Pi.single · 1) lt).trans (by rw [gramOn_bilin_single])

/-- The Gram-Schmidt vector in coordinates. -/
theorem exists_quad_eq_gsSq (i : Fin n) :
    ∃ x : Fin n → K, x i = 1 ∧ (∀ j, i < j → x j = 0) ∧ quad G x = gsSq G i :=
  ⟨gsCoef G i, by simp [gsCoef_of_le], fun j hj => by simp [gsCoef_of_le G hj.le, hj.ne], quad_gsCoef hG i⟩

variable (h0 : ∀ i, gsSq G i ≠ 0)
include h0

theorem isGramSchmidt_gsCoef : IsGramSchmidt G.bilin (Pi.single · 1) (gsCoef G) :=
  funext (gsCoef_eq_gramSchmidt hG) ▸ isGramSchmidt_of_gsSq_ne_zero hG.bilin_comm (gramOn_bilin_single G ▸ h0 :)

/-- The `LDLᵀ` decomposition. -/
theorem eq_ldlU : G = (ldlU G)ᵀ * diagonal (gsSq G) * ldlU G := by
  have units := comb_gramSchmidt hG.bilin_comm fun i => Pi.single i 1
  rw [gramOn_bilin_single, ← funext (gsCoef_eq_gramSchmidt hG)] at units
  have middle := (isGramSchmidt_gsCoef hG h0).gramOn_eq_diagonal hG.bilin_comm
  simp only [bilin_self, quad_gsCoef hG] at middle
  have change := gramOn_comb G.bilin (gsCoef G) (ldlU G)ᵀ
  rwa [units, gramOn_bilin_single, middle] at change

/-- The dual vector `G x` is the point `x`: `⟨x, β̃ᵢ⟩ = ‖β̃ᵢ‖² (xᵢ - cᵢ(x))`. -/
theorem gsDual_mulVec (x : Fin n → K) (i : Fin n) : gsDual G (G *ᵥ x) i = gsSq G i * (x i - gsCenter G x i) := by
  conv_lhs => arg 2; rw [eq_ldlU hG h0, ← mulVec_mulVec, ← mulVec_mulVec]
  rw [gsDual, inv_mulVec_cancel _ (by simp), mulVec_diagonal, ldlU_mulVec]

end QL

open QL in
/-- The component of `∑ xⱼ vⱼ` along `ṽ_i`. -/
theorem LinearMap.BilinForm.apply_sum_gramSchmidt {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {B : LinearMap.BilinForm K V} (hB : IsAnisotropic B) {r : ℕ} {v : Fin r → V} (hv : LinearIndependent K v)
    (x : Fin r → K) (i : Fin r) :
    B (∑ j, x j • v j) (B.gramSchmidt v i) = gsSq (gramOn B v) i * (x i - gsCenter (gramOn B v) x i) := by
  rw [hB.symm, gramSchmidt_eq_sum hB.symm, apply_sum_smul, castVec_id, ← gramOn_mulVec,
    dotProduct_gsCoef,
    gsDual_mulVec (G := gramOn B v) (.ext fun _ _ => hB.symm ..) (gsSq_gramOn_ne_zero hB hv)]
