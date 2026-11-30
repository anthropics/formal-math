/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Place.Mean
import Mathlib.RingTheory.Ideal.Norm.RelNorm
import QL.NumberField.Place.Above
import QL.Comb.Sums

/-! # Fractional ideals: elements, products, norms -/

public section

namespace QL

open NumberField Module FractionalIdeal
open scoped nonZeroDivisors

variable {E : Type} [Field E] {𝔞 𝔟 : FractionalIdealOf E} {x : E}

theorem exists_mem_ne_zero (h : 𝔞 ≠ 0) : ∃ a ∈ 𝔞, a ≠ 0 :=
  (Submodule.ne_bot_iff _).1 (FractionalIdeal.coeToSubmodule_ne_bot.2 h)

/-- `x ∈ 𝓞`, in the two forms. -/
theorem isIntegral_iff_mem_one : IsIntegral ℤ x ↔ x ∈ (1 : FractionalIdealOf E) :=
  ⟨fun h => FractionalIdeal.coe_mem_one _ (⟨x, h⟩ : 𝓞 E), fun h => by
    obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 h
    exact a.2⟩

theorem _root_.FractionalIdeal.prod_mem_prod {σ : Type} {s : Finset σ} {𝔞 : σ → FractionalIdealOf E} {c : σ → E}
    (h : ∀ i ∈ s, c i ∈ 𝔞 i) :
    ∏ i ∈ s, c i ∈ ∏ i ∈ s, 𝔞 i :=
  Finset.prod_rel (· ∈ ·) (FractionalIdeal.one_mem_one _) FractionalIdeal.mul_mem_mul h

theorem mem_span_of_mem_prod {σ : Type} [Fintype σ] {𝔞 : σ → FractionalIdealOf E} {a : E} (ha : a ∈ ∏ i, 𝔞 i) :
    a ∈ Submodule.span (𝓞 E) {z | ∃ c : σ → E, (∀ i, c i ∈ 𝔞 i) ∧ z = ∏ i, c i} := by
  have e : ((∏ i, 𝔞 i : FractionalIdealOf E) : Submodule (𝓞 E) E) = ∏ i, Submodule.span (𝓞 E) (𝔞 i : Set E) :=
    Finset.prod_hom_rel (r := fun (I : FractionalIdealOf E) (J : Submodule (𝓞 E) E) => (I : Submodule (𝓞 E) E) = J)
      FractionalIdeal.coe_one fun i _ _ h => by
        rw [FractionalIdeal.coe_mul, h]
        exact congrArg (· * _) (Submodule.span_eq _).symm
  have h : a ∈ ((∏ i, 𝔞 i : FractionalIdealOf E) : Submodule (𝓞 E) E) := ha
  rw [e, Submodule.prod_span] at h
  exact Submodule.span_mono (fun z hz => ((Set.mem_fintype_prod _ _).1 hz).imp fun _ h => ⟨h.1, h.2.symm⟩) h

variable [NumberField E]

/-- To contain is to divide. -/
theorem exists_eq_mul_coeIdeal (h₀ : 𝔟 ≠ 0) (h : 𝔞 ≤ 𝔟) : ∃ J : Ideal (𝓞 E), 𝔞 = 𝔟 * J := by
  obtain ⟨J, hJ⟩ := le_one_iff_exists_coeIdeal.1 ((mul_le_mul_left h 𝔟⁻¹).trans_eq (mul_inv_cancel₀ h₀))
  exact ⟨J, by rw [hJ, mul_comm, inv_mul_cancel_right₀ h₀]⟩

/-- Every element of `E` has a nonzero integer multiple in a nonzero fractional ideal. -/
theorem exists_zsmul_mem (hI : 𝔞 ≠ 0) (x : E) : ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ 𝔞 := by
  obtain ⟨a, ha, a0⟩ := exists_mem_ne_zero hI
  obtain ⟨n, hn, h⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ E).2 (.of_finite ℚ (x / a))).exists_integral_multiple
  have : n • (x / a) * a ∈ 𝔞 := Submodule.smul_mem _ (⟨_, h⟩ : 𝓞 E) ha
  exact ⟨n, hn, by rwa [smul_mul_assoc, div_mul_cancel₀ _ a0] at this⟩

/-! ## Norms -/

theorem absNorm_pos (h : 𝔞 ≠ 0) : (0 : ℝ) < absNorm 𝔞 :=
  mod_cast (absNorm_nonneg 𝔞).lt_of_ne' fun e => h (absNorm_eq_zero_iff.1 e)

theorem absNorm_le_of_le (h₀ : 𝔞 ≠ 0) (h : 𝔞 ≤ 𝔟) : absNorm 𝔟 ≤ absNorm 𝔞 := by
  obtain ⟨J, rfl⟩ := exists_eq_mul_coeIdeal (ne_bot_of_le_ne_bot h₀ h) h
  have norm_ne : Ideal.absNorm J ≠ 0 := Ideal.absNorm_eq_zero_iff.not.2 (by rintro rfl; simp at h₀)
  rw [map_mul, coeIdeal_absNorm]
  exact le_mul_of_one_le_right (absNorm_nonneg 𝔟) (mod_cast Nat.one_le_iff_ne_zero.2 norm_ne)

/-- The norm of a nonzero element of an ideal is at least the norm of the ideal. -/
theorem absNorm_le_abs_norm (hx : x ∈ 𝔞) (h0 : x ≠ 0) : (absNorm 𝔞 : ℝ) ≤ |(Algebra.norm ℚ x : ℝ)| := by
  rw [← Rat.cast_abs, ← absNorm_span_singleton (𝓞 E)]
  exact_mod_cast absNorm_le_of_le (spanSingleton_ne_zero_iff.2 h0) (spanSingleton_le_iff_mem.2 hx)

/-- PAPER. P01 (10.1), the inequality. -/
theorem log_absNorm_le {𝕜 : Type} [RCLike 𝕜] [AllPlaces E 𝕜] {𝔞 : FractionalIdealOf E} {x : E} (hx : x ∈ 𝔞)
    (h0 : x ≠ 0) :
    Real.log (FractionalIdeal.absNorm 𝔞) / finrank ℚ E ≤ mean fun v : Place E 𝕜 => Real.log ‖v x‖ := by
  have ne_zero : 𝔞 ≠ 0 := fun zero => h0 ((mem_zero_iff _).1 (zero ▸ hx))
  rw [mean_log_abs h0]
  exact div_le_div_of_nonneg_right (Real.log_le_log (absNorm_pos ne_zero) (absNorm_le_abs_norm hx h0)) degree_pos.le

theorem absNorm_extend {E' : Type} [Field E'] [NumberField E'] [Algebra E E'] (𝔞 : FractionalIdealOf E) :
    absNorm (𝔞.extendedHom E' (𝓞 E')) = absNorm 𝔞 ^ finrank E E' := by
  have h (I : Ideal (𝓞 E)) : absNorm ((I : FractionalIdealOf E).extendedHom E' (𝓞 E')) =
      absNorm (I : FractionalIdealOf E) ^ finrank E E' := by
    rw [extendedHom_coeIdeal_eq_map, coeIdeal_absNorm, coeIdeal_absNorm,
      Ideal.absNorm_algebraMap, IsFractionRing.finrank_eq (𝓞 E) E (𝓞 E') E', Nat.cast_pow]
  have e := h 𝔞.num
  rw [← 𝔞.den_mul_self_eq_num', ← coeIdeal_span_singleton, map_mul, map_mul, map_mul, mul_pow, h] at e
  exact mul_left_cancel₀ (pow_ne_zero _ (by simp)) e

end QL
