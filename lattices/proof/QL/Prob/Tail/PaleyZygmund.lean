/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Measure.Inequalities

/-! # The Paley-Zygmund inequality -/

public section

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℝ}

/-- The Paley-Zygmund inequality, for `E g = T` and `E g² ≤ c T²`. -/
theorem paley_zygmund [IsProbabilityMeasure μ] (hm : Measurable g) (hg : MemLp g 2 μ) {T a c : ℝ}
    (hT : 0 < T) (ha : 0 ≤ a) (ha' : a < 1) (hc : 0 < c) (mean : ∫ x, g x ∂μ = T)
    (square : ∫ x, g x ^ 2 ∂μ ≤ c * T ^ 2) : (1 - a) ^ 2 / c ≤ μ.real {x | a * T ≤ g x} := by
  set A := {x | a * T ≤ g x}
  have hA : MeasurableSet A := measurableSet_le measurable_const hm
  have int : Integrable g μ := hg.integrable one_le_two
  have outside : ∫ x in Aᶜ, g x ∂μ ≤ a * T :=
    calc ∫ x in Aᶜ, g x ∂μ ≤ ∫ _ in Aᶜ, a * T ∂μ :=
          setIntegral_mono_on int.integrableOn integrableOn_const hA.compl fun x hx => le_of_not_ge hx
      _ = μ.real Aᶜ * (a * T) := by simp
      _ ≤ a * T := mul_le_of_le_one_left (by positivity) measureReal_le_one
  have inside : (1 - a) * T ≤ ∫ x in A, g x ∂μ := by linarith [integral_add_compl hA int]
  rw [div_le_iff₀ hc]
  refine le_of_mul_le_mul_right ?_ (pow_pos hT 2)
  calc (1 - a) ^ 2 * T ^ 2 = ((1 - a) * T) ^ 2 := by ring
    _ ≤ (∫ x in A, g x ∂μ) ^ 2 := pow_le_pow_left₀ (mul_pos (sub_pos.2 ha') hT).le inside 2
    _ ≤ (∫ x, g x ^ 2 ∂μ) * μ.real A := sq_setIntegral_le hg A
    _ ≤ c * T ^ 2 * μ.real A := by gcongr
    _ = μ.real A * c * T ^ 2 := by ring

end MeasureTheory
