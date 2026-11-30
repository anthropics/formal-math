/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import QL.Tactic.Small
import Mathlib.MeasureTheory.Integral.Prod

/-! # Means of functions that are bounded outside an exceptional set -/

public section

open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

/-- The two tails. -/
theorem measureReal_le_abs_le [IsFiniteMeasure μ] (f : α → ℝ) (t : ℝ) :
    μ.real {x | t ≤ |f x|} ≤ μ.real {x | t ≤ f x} + μ.real {x | f x ≤ -t} :=
  (measureReal_mono fun x hx => by simpa only [Set.mem_union, Set.mem_ofPred_eq, le_abs, le_neg] using hx).trans
    (measureReal_union_le ..)

/-- A function that is at most `a` on a set of probability at least `p`, and at most `b` everywhere. -/
theorem lintegral_le_of_two [IsProbabilityMeasure μ] {A : Set α}
    (hA : MeasurableSet A) {F : α → ℝ≥0∞} {a b p : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hp : p ≤ μ.real A) (h₁ : ∀ x ∈ A, F x ≤ .ofReal a) (h₂ : ∀ x, F x ≤ .ofReal b) :
    ∫⁻ x, F x ∂μ ≤ .ofReal (p * a + (1 - p) * b) := by
  rw [← lintegral_add_compl _ hA]
  refine le_trans
    (add_le_add (setLIntegral_mono measurable_const h₁) (setLIntegral_mono measurable_const fun x _ => h₂ x)) ?_
  rw [setLIntegral_const, setLIntegral_const, ← ofReal_measureReal, ← ofReal_measureReal (s := Aᶜ),
    ← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul (ha.trans hab),
    ← ENNReal.ofReal_add (by positivity) (by positivity [ha.trans hab]), probReal_compl_eq_one_sub hA]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

/-! ## Functions with values in `[0, 1]` -/

theorem _root_.Set.indicator_one_mem_Icc {α : Type*} (A : Set α) (a : α) :
    A.indicator (1 : α → ℝ) a ∈ Set.Icc 0 1 := by
  by_cases h : a ∈ A <;> simp [h]

namespace Measure

variable [IsProbabilityMeasure μ]

variable (μ) in
theorem integral_mem_Icc (h : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) : ∫ x, f x ∂μ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨integral_nonneg fun x => (h x).1, (integral_mono_of_nonneg (.of_forall fun x => (h x).1) (integrable_const 1)
    (.of_forall fun x => (h x).2)).trans_eq (by simp)⟩

/-- The mean of a function that is at most `1`, and at most `b` outside `bad`. -/
theorem integral_le_real_add {bad : Set α} (hbad : MeasurableSet bad) {b : ℝ} (hb : 0 ≤ b)
    (mem : ∀ᵐ x ∂μ, f x ∈ Set.Icc 0 1) (le : ∀ᵐ x ∂μ, x ∉ bad → f x ≤ b) : ∫ x, f x ∂μ ≤ μ.real bad + b := by
  have integrable : Integrable (bad.indicator fun _ => (1 : ℝ)) μ := (integrable_const _).indicator hbad
  have pointwise : ∀ᵐ x ∂μ, f x ≤ bad.indicator (fun _ => 1) x + b := by
    filter_upwards [mem, le] with x mem le
    by_cases hx : x ∈ bad
    · simpa [hx] using mem.2.trans (le_add_of_nonneg_right hb)
    · simpa [hx] using le hx
  calc ∫ x, f x ∂μ ≤ ∫ x, bad.indicator (fun _ => 1) x + b ∂μ :=
        integral_mono_of_nonneg (mem.mono fun _ => And.left) (integrable.add (integrable_const b)) pointwise
    _ = μ.real bad + b := by simp [integral_add integrable (integrable_const b), integral_indicator hbad]

/-- Functions with values in `[0, 1]` that are close outside an exceptional set have close expectations. -/
theorem abs_integral_sub_le_of_close (hf : Measurable f) (hg : Measurable g)
    (memf : ∀ᵐ x ∂μ, f x ∈ Set.Icc (0 : ℝ) 1) (memg : ∀ᵐ x ∂μ, g x ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε)
    (bad : Set α) (close : ∀ᵐ x ∂μ, x ∉ bad → |f x - g x| ≤ ε) : |∫ x, f x ∂μ - ∫ x, g x ∂μ| ≤ ε + μ.real bad := by
  rw [← integral_sub (.of_mem_Icc 0 1 hf.aemeasurable memf) (.of_mem_Icc 0 1 hg.aemeasurable memg), add_comm,
    Measure.real, ← measure_toMeasurable bad]
  refine abs_integral_le_integral_abs.trans (integral_le_real_add (measurableSet_toMeasurable μ bad) hε ?_
    (close.mono fun x hx good => hx fun h => good (subset_toMeasurable μ bad h)))
  filter_upwards [memf, memg] with x hfx hgx
  exact ⟨abs_nonneg _, abs_le.2 ⟨by linarith [hfx.1, hgx.2], by linarith [hfx.2, hgx.1]⟩⟩

/-- Two expectations are compared given the first variable, outside an exceptional set. -/
theorem abs_integral_prod_sub_le {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsProbabilityMeasure ν]
    {f g : α × β → ℝ} (hf : Measurable f) (hg : Measurable g) (memf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (memg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) (bad : Set α)
    (close : ∀ᵐ a ∂μ, a ∉ bad → |∫ b, f (a, b) ∂ν - ∫ b, g (a, b) ∂ν| ≤ ε) :
    |∫ x, f x ∂μ.prod ν - ∫ x, g x ∂μ.prod ν| ≤ ε + μ.real bad := by
  rw [integral_prod _ (.of_mem_Icc 0 1 hf.aemeasurable (.of_forall memf)),
    integral_prod _ (.of_mem_Icc 0 1 hg.aemeasurable (.of_forall memg))]
  exact abs_integral_sub_le_of_close hf.stronglyMeasurable.integral_prod_right'.measurable
    hg.stronglyMeasurable.integral_prod_right'.measurable (.of_forall fun _ => ν.integral_mem_Icc fun _ => memf _)
    (.of_forall fun _ => ν.integral_mem_Icc fun _ => memg _) hε bad close

end Measure

end MeasureTheory
