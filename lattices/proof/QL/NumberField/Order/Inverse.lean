/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Order.House

/-! # The inverse of an algebraic integer -/

public section

namespace QL.NumberFields

open NumberField Module

variable {K : Type} [Field K] [NumberField K] {x : K} {m : ℕ} {w : 𝓞 K}

theorem prod_norm_le (h : house K x ≤ 2 ^ m) (s : Finset (K →+* ℂ)) :
    ∏ σ ∈ s, ‖σ x‖ ≤ 2 ^ (finrank ℚ K * m) :=
  calc ∏ σ ∈ s, ‖σ x‖ ≤ ∏ _ ∈ s, 2 ^ m := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun σ _ => house_le_iff.1 h σ
    _ = 2 ^ (s.card * m) := by rw [Finset.prod_const, pow_mul']
    _ ≤ 2 ^ (finrank ℚ K * m) := by
        gcongr
        · exact one_le_two
        · exact s.card_le_univ.trans_eq (Embeddings.card K ℂ)

theorem natAbs_norm_eq_prod (w : 𝓞 K) : ((Algebra.norm ℤ w).natAbs : ℝ) = ∏ σ : K →+* ℂ, ‖σ w‖ := by
  rw [← norm_prod, ← norm_eq_prod_hom, ← Algebra.coe_norm_int]
  simp

theorem natAbs_norm_pos (hw : w ≠ 0) : 0 < (Algebra.norm ℤ w).natAbs :=
  Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 hw)

theorem isIntegral_norm_mul_inv (hw : w ≠ 0) : IsIntegral ℤ ((Algebra.norm ℤ w).natAbs * (w : K)⁻¹) := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {w}))
  rw [Ideal.absNorm_span_singleton] at hu
  rw [← map_natCast (algebraMap (𝓞 K) K), ← hu, map_mul, mul_inv_cancel_right₀ (RingOfIntegers.coe_ne_zero_iff.2 hw)]
  exact u.isIntegral_coe

/-- The norm is at least one, so a conjugate of the inverse is bounded by the product of the other conjugates. -/
theorem house_inv_le (hw : w ≠ 0) (h : house K w ≤ 2 ^ m) : house K (w : K)⁻¹ ≤ 2 ^ (finrank ℚ K * m) := by
  classical
  refine house_le_iff.2 fun σ => ?_
  rw [map_inv₀, norm_inv, inv_le_iff_one_le_mul₀' (norm_pos_iff.2 ((map_ne_zero σ).2 (mod_cast hw)))]
  calc (1 : ℝ) ≤ (Algebra.norm ℤ w).natAbs := mod_cast natAbs_norm_pos hw
    _ = ‖σ w‖ * ∏ τ ∈ Finset.univ.erase σ, ‖τ w‖ :=
        (natAbs_norm_eq_prod w).trans (Finset.mul_prod_erase _ _ (Finset.mem_univ σ)).symm
    _ ≤ ‖σ w‖ * 2 ^ (finrank ℚ K * m) := mul_le_mul_of_nonneg_left (prod_norm_le h _) (norm_nonneg _)

end QL.NumberFields
