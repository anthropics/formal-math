/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Basic

/-! # Discrete distributions as measures -/

public section

open MeasureTheory
open scoped ENNReal

namespace PMF

variable {α : Type*} [MeasurableSpace α] (μ : PMF α) {f : α → ℝ} {A : Set α}

theorem real_toMeasure (hA : MeasurableSet A) : μ.toMeasure.real A = μ.prob A := by
  rw [Measure.real, toMeasure_apply_eq_toOuterMeasure_apply _ hA, prob]

theorem ae_toMeasure {p : α → Prop} (hp : MeasurableSet {a | p a}) (h : ∀ a ∈ μ.support, p a) :
    ∀ᵐ a ∂μ.toMeasure, p a := by
  refine ae_iff.2 ((toMeasure_apply_eq_zero_iff _ hp.compl).2 ?_)
  exact Set.disjoint_left.2 fun a ha hn => hn (h a ha)

private theorem toMeasure_eq_sum : μ.toMeasure = Measure.sum fun a : μ.support => μ a • Measure.dirac (a : α) := by
  ext s hs
  rw [Measure.sum_apply _ hs, toMeasure_apply_eq_toOuterMeasure_apply _ hs, toOuterMeasure_apply,
    tsum_subtype μ.support fun a => (μ a • Measure.dirac a) s]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ μ.support
  · by_cases h : a ∈ s <;> simp [ha, h, hs]
  · simp [ha, (μ.apply_eq_zero_iff a).2 ha, Set.indicator]

variable [MeasurableSingletonClass α] {E : Type*} [NormedAddCommGroup E]

theorem lintegral_toMeasure (f : α → ℝ≥0∞) : ∫⁻ a, f a ∂μ.toMeasure = ∑' a, μ a * f a := by
  rw [toMeasure_eq_sum, lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  exact tsum_subtype_eq_of_support_subset (f := fun a => μ a * f a) (Function.support_mul_subset_left ..)

theorem ae_of_support {p : α → Prop} (h : ∀ a ∈ μ.support, p a) : ∀ᵐ a ∂μ.toMeasure, p a :=
  (μ.ae_toMeasure μ.support_countable.measurableSet fun _ => id).mono h

/-- A probability measure that lives on a countable set is a discrete distribution. -/
theorem exists_toMeasure_eq (ρ : Measure α) [IsProbabilityMeasure ρ] {S : Set α} (hS : S.Countable)
    (h : ∀ᵐ a ∂ρ, a ∈ S) : ∃ μ : PMF α, μ.toMeasure = ρ := by
  have := hS.to_subtype
  have := (MeasurableEmbedding.subtype_coe hS.measurableSet).isProbabilityMeasure_comap (by simpa using h)
  refine ⟨(ρ.comap ((↑) : S → α)).toPMF.map (↑), ?_⟩
  rw [← toMeasure_map _ _ measurable_subtype_coe, Measure.toPMF_toMeasure, map_comap_subtype_coe hS.measurableSet,
    Measure.restrict_eq_self_of_ae_mem h]

theorem integrable_toMeasure_iff {f : α → E} : Integrable f μ.toMeasure ↔ Summable fun a => μ.real a * ‖f a‖ := by
  have := μ.support_countable.to_subtype
  rw [toMeasure_eq_sum, integrable_sum_dirac_iff fun a : μ.support => μ.apply_ne_top a]
  exact (summable_subtype_iff_indicator (f := fun a => μ.real a * ‖f a‖)).trans
    (by rw [Set.indicator_eq_self.2 fun a ha => mem_support_iff_real.2 (left_ne_zero_of_mul ha)])

theorem integral_toMeasure [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : α → E) :
    ∫ a, f a ∂μ.toMeasure = ∑' a, μ.real a • f a := by
  have := μ.support_countable.to_subtype
  rw [toMeasure_eq_sum, integral_sum_dirac fun a : μ.support => μ.apply_ne_top a]
  exact tsum_subtype_eq_of_support_subset (f := fun a => μ.real a • f a)
    fun a ha => mem_support_iff_real.2 (left_ne_zero_of_smul ha)

theorem integral_eq_ex (f : α → ℝ) : ∫ a, f a ∂μ.toMeasure = μ.expectation f := μ.integral_toMeasure f

theorem integrable_iff_summable : Integrable f μ.toMeasure ↔ Summable fun a => μ.real a * f a := by
  rw [integrable_toMeasure_iff, ← summable_norm_iff (f := fun a => μ.real a * f a)]
  simp only [norm_mul, Real.norm_of_nonneg (μ.real_nonneg _)]

theorem memLp_two_iff [DiscreteMeasurableSpace α] : MemLp f 2 μ.toMeasure ↔ Summable fun a => μ.real a * f a ^ 2 :=
  (memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable).trans μ.integrable_iff_summable

end PMF
