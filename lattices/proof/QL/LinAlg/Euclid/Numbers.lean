/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Euclid.Schmidt
public import QL.LinAlg.Gram.Ldl

/-! # The Gram-Schmidt numbers `gsSq`, `gsMu` of vectors in a Euclidean space -/

public section

namespace QL

open Matrix InnerProductSpace Euclid
open LinearMap.BilinForm (apply_gramSchmidt_self apply_gramSchmidt_div apply_sum_gramSchmidt)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n : ℕ} {v : Fin n → F}

/-- PAPER. The recursion `gsSq` on the Gram matrix gives the squared Gram-Schmidt norms; so the reduced bases of P04
Section 2.1 are read. -/
theorem gsSq_gram (v : Fin n → F) (i : Fin n) : gsSq (gram ℝ v) i = ‖gramSchmidt ℝ v i‖ ^ 2 := by
  rw [← gramOn_innerₗ, ← apply_gramSchmidt_self isInner_innerₗ.symm, gramSchmidt_innerₗ, ← real_inner_self_eq_norm_sq]
  rfl

theorem gsMu_gram {i j : Fin n} (h : i < j) :
    gsMu (gram ℝ v) j i = ⟪v j, gramSchmidt ℝ v i⟫_ℝ / ‖gramSchmidt ℝ v i‖ ^ 2 := by
  rw [← gramOn_innerₗ, ← apply_gramSchmidt_div isInner_innerₗ.symm v h, gramSchmidt_innerₗ,
    ← real_inner_self_eq_norm_sq]
  rfl

/-- The component of `∑ xⱼ vⱼ` along the `i`-th Gram-Schmidt vector. -/
theorem sum_inner_gramSchmidtVector (hv : LinearIndependent ℝ v) (x : Fin n → ℝ) (i : Fin n) :
    ⟪∑ j, x j • v j, gramSchmidt ℝ v i⟫_ℝ =
      ‖gramSchmidt ℝ v i‖ ^ 2 * (x i - gsCenter (gram ℝ v) x i) := by
  rw [← gsSq_gram, ← gramSchmidt_innerₗ]
  exact apply_sum_gramSchmidt isAnisotropic_innerₗ hv x i

variable {G : Matrix (Fin n) (Fin n) ℚ} (hv : gram ℝ v = G.map (Rat.castHom ℝ))
include hv

/-- The basis in terms of the Gram-Schmidt vectors, by the factors of a rational Gram matrix. -/
theorem Euclid.eq_sum_ldlU (l : Fin n) : v l = ∑ a, ((ldlU G a l : ℚ) : ℝ) • gramSchmidt ℝ v a := by
  simpa only [comb_apply, gramSchmidt_innerₗ, gramOn_innerₗ, hv, ldlU_map] using!
    (congrFun (LinearMap.BilinForm.comb_gramSchmidt isInner_innerₗ.symm v) l).symm

/-- The Gram-Schmidt vectors in terms of the basis. -/
theorem Euclid.gramSchmidtVector_eq_sum_ldlU_inv (j : Fin n) :
    gramSchmidt ℝ v j = ∑ l, ((ldlU G)⁻¹ l j : ℝ) • v l := by
  simpa only [comb_apply, gramSchmidt_innerₗ, gramOn_innerₗ, hv, ldlU_map, inv_map_ringHom] using!
    congrFun (LinearMap.BilinForm.gramSchmidt_eq_comb isInner_innerₗ.symm v) j

end QL
