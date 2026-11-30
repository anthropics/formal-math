/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.NumberField.Ideal.Basic
import QL.NumberField.Place.Above

/-! # The codifferent; the normalized trace and `𝓞^♯` (P01 Definition 15.1) -/

public section

namespace QL

open NumberField Module FractionalIdeal

variable {E : Type} [Field E] [NumberField E] {x : E}

namespace NumberFields

theorem codifferent_ne_zero : codifferent E ≠ 0 := dual_ne_zero ℤ ℚ one_ne_zero

/-- PAPER. P01 Definition 29.1, last item: the codifferent is the inverse different. -/
theorem inv_codiff {K : Type} [Field K] [NumberField K] :
    (codifferent K)⁻¹ = (differentIdeal ℤ (𝓞 K) : FractionalIdealOf K) := (coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)).symm

theorem mem_codifferent_iff_trace :
    x ∈ codifferent E ↔ ∀ y : E, IsIntegral ℤ y → ∃ z : ℤ, Algebra.trace ℚ E (x * y) = z :=
  (mem_dual one_ne_zero).trans (forall_congr' fun _ => imp_congr isIntegral_iff_mem_one.symm
    (exists_congr fun _ => eq_comm))

end NumberFields

open NumberFields

theorem tr_apply (x : E) : tr x = Algebra.trace ℚ E x / finrank ℚ E := by simp [tr, div_eq_inv_mul]

theorem tr_eq_mean [IsTotallyReal E] (a : E) : (tr a : ℝ) = mean fun v : Place E => v a := by
  rw [tr_apply, mean, ← trace_eq_sum]
  push_cast
  rfl

/-- PAPER. P01 Definition 15.1 and the sentence after it: `N` times the codifferent is `{x | tr (x 𝓞) ⊆ ℤ}`. -/
theorem mem_sharp {x : E} : x ∈ sharp E ↔ ∀ y : E, IsIntegral ℤ y → ∃ z : ℤ, tr (x * y) = z := by
  have degree_ne : (finrank ℚ E : E) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have tr_eq (z y : E) : tr (finrank ℚ E * z * y) = Algebra.trace ℚ E (z * y) := by
    rw [tr_apply, mul_assoc, ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  obtain ⟨z, rfl⟩ := mul_left_surjective₀ degree_ne x
  simp only [sharp, mem_singleton_mul, mul_right_inj' degree_ne, exists_eq_right', mem_codifferent_iff_trace, tr_eq]

theorem sharp_ne_zero : sharp E ≠ 0 :=
  mul_ne_zero (spanSingleton_ne_zero_iff.2 (Nat.cast_ne_zero.2 finrank_pos.ne')) codifferent_ne_zero

end QL
