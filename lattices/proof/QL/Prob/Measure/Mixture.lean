/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Measure.Meas
public import QL.Prob.Pmf.TwoSteps
import QL.Prob.Pmf.Uniform
public import PaperDetails.Common.Mixtures

/-! # Mixtures of measures with weights from a discrete distribution -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PMF

variable {α β γ : Type*} [MeasurableSpace β] (μ ν : PMF α) (K K' : α → Measure β)

theorem mix_apply {B : Set β} (hB : MeasurableSet B) : μ.mix K B = ∑' a, μ a * K a B := by
  simp [mix, Measure.sum_apply _ hB]

theorem lintegral_mix (f : β → ℝ≥0∞) : ∫⁻ x, f x ∂μ.mix K = ∑' a, μ a * ∫⁻ x, f x ∂K a := by
  simp [mix, lintegral_sum_measure, lintegral_smul_measure]

instance [∀ a, IsProbabilityMeasure (K a)] : IsProbabilityMeasure (μ.mix K) :=
  ⟨by simp [mix_apply _ _ .univ]⟩

theorem real_mix [∀ a, IsProbabilityMeasure (K a)] {B : Set β} (hB : MeasurableSet B) :
    (μ.mix K).real B = μ.expectation fun a => (K a).real B := by
  rw [Measure.real, mix_apply _ _ hB, ENNReal.tsum_toReal_eq fun a =>
    ENNReal.mul_ne_top (μ.apply_ne_top a) (measure_ne_top _ _)]
  exact tsum_congr fun a => ENNReal.toReal_mul

@[simp] theorem pure_mix (a : α) : (pure a).mix K = K a := by
  ext B hB
  rw [mix_apply _ _ hB, tsum_pure_mul]

theorem mix_map (f : γ → α) (μ : PMF γ) : (μ.map f).mix K = μ.mix fun c => K (f c) := by
  ext B hB
  simp only [mix_apply _ _ hB, tsum_map_mul]

theorem mix_bind (f : γ → PMF α) (μ : PMF γ) : (μ.bind f).mix K = μ.mix fun c => (f c).mix K := by
  ext B hB
  simp only [mix_apply _ _ hB, tsum_bind_mul]

theorem map_mix [MeasurableSpace γ] {f : β → γ} (hf : Measurable f) : (μ.mix K).map f = μ.mix fun a => (K a).map f := by
  ext B hB
  simp only [Measure.map_apply hf hB, mix_apply _ _ hB, mix_apply _ _ (hf hB)]

@[simp] theorem mix_const (κ : Measure β) : (μ.mix fun _ => κ) = κ := by
  ext B hB
  rw [mix_apply _ _ hB, tsum_mul_const]

/-- Independent draws from two discrete distributions may be exchanged. -/
theorem mix_comm (ν : PMF γ) (K : α → γ → Measure β) :
    (μ.mix fun a => ν.mix (K a)) = ν.mix fun c => μ.mix fun a => K a c := by
  ext B hB
  simp only [mix_apply _ _ hB, μ.tsum_mul_comm]

theorem mix_dirac (μ : PMF β) : μ.mix Measure.dirac = μ.toMeasure := by
  ext B hB
  rw [mix_apply _ _ hB, toMeasure_apply _ hB]
  exact tsum_congr fun a => by by_cases ha : a ∈ B <;> simp [ha, hB]

theorem mix_congr {μ : PMF α} {K K' : α → Measure β} (h : ∀ a ∈ μ.support, K a = K' a) : μ.mix K = μ.mix K' := by
  ext B hB
  rw [mix_apply _ _ hB, mix_apply _ _ hB]
  exact tsum_mul_congr fun a ha => by rw [h a ha]

theorem integral_mix {f : β → ℝ} (hf : Integrable f (μ.mix K)) :
    ∫ x, f x ∂μ.mix K = μ.expectation fun a => ∫ x, f x ∂K a := by
  rw [mix, integral_sum_measure hf]
  simp only [integral_smul_measure]
  rfl

theorem toMeasure_map_eq_mix_dirac (x : α → β) : (μ.map x).toMeasure = μ.mix fun a => .dirac (x a) := by
  simp only [← mix_dirac, mix_map]

theorem lintegral_toMeasure_map (φ : α → β) {g : β → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ b, g b ∂(μ.map φ).toMeasure = ∑' a, μ a * g (φ a) := by
  simp only [toMeasure_map_eq_mix_dirac, lintegral_mix, lintegral_dirac' _ hg]

theorem mix_toMeasure (f : α → PMF β) : (μ.mix fun a => (f a).toMeasure) = (μ.bind f).toMeasure := by
  ext B hB
  simp only [mix_apply _ _ hB, toMeasure_apply_eq_toOuterMeasure_apply _ hB, toOuterMeasure_bind_apply]

theorem mix_uniform_comp [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ] {f : α → γ} (hf : f.Bijective)
    (K : γ → Measure β) : ((uniformOfFintype α).mix fun a => K (f a)) = (uniformOfFintype γ).mix K := by
  rw [← mix_map, map_uniform_of_bijective hf]

theorem mix_uniform_prod [Fintype α] [Nonempty α] [Fintype γ] [Nonempty γ] (K : α × γ → Measure β) :
    (uniformOfFintype (α × γ)).mix K =
      (uniformOfFintype α).mix fun a => (uniformOfFintype γ).mix fun b => K (a, b) := by
  simp only [uniform_prod, mix_bind, mix_map]

section
variable [MeasurableSpace γ]

theorem bind_mix {L : β → Measure γ} (hL : Measurable L) : (μ.mix K).bind L = μ.mix fun a => (K a).bind L := by
  ext B hB
  simp only [Measure.bind_apply hB hL.aemeasurable, lintegral_mix, mix_apply _ _ hB]

theorem toMeasure_bind (μ : PMF β) {L : β → Measure γ} (hL : Measurable L) : μ.toMeasure.bind L = μ.mix L := by
  simp only [← mix_dirac, bind_mix _ _ hL, Measure.dirac_bind hL]

theorem mix_prod (ν : Measure γ) [SFinite ν] : (μ.mix K).prod ν = μ.mix fun a => (K a).prod ν := by
  ext B hB
  simp only [Measure.prod_apply hB, lintegral_mix, mix_apply _ _ hB]

theorem toMeasure_prod_eq_mix (μ : PMF β) (ν : Measure γ) [SFinite ν] :
    μ.toMeasure.prod ν = μ.mix fun a => ν.map (a, ·) := by
  rw [← mix_dirac, mix_prod]
  simp only [Measure.dirac_prod]

theorem measurable_mix [Countable α] {μ : γ → PMF α} {K : γ → α → Measure β} (hμ : Meas μ)
    (hK : ∀ a, Measurable fun t => K t a) : Measurable fun t => (μ t).mix (K t) :=
  Measure.measurable_of_measurable_coe _ fun B hB => by
    simp only [mix_apply _ _ hB]
    exact .tsum fun a => (hμ a).mul ((Measure.measurable_coe hB).comp (hK a))

/-- A discrete and a continuous choice may be made in either order. -/
theorem _root_.MeasureTheory.Measure.bind_mix_comm [Countable α] (μ : Measure γ) (u : PMF α)
    {L : γ → α → Measure β} (hL : ∀ i, Measurable (L · i)) :
    (μ.bind fun x => u.mix (L x)) = u.mix fun i => μ.bind (L · i) := by
  ext B hB
  have mass (i) : Measurable fun x => L x i B := (Measure.measurable_coe hB).comp (hL i)
  rw [Measure.bind_apply hB (PMF.measurable_mix (.const u) hL).aemeasurable]
  simp only [PMF.mix_apply _ _ hB, Measure.bind_apply hB (hL _).aemeasurable]
  rw [lintegral_tsum fun i => ((mass i).const_mul _).aemeasurable]
  exact tsum_congr fun i => lintegral_const_mul _ (mass i)

/-- Expectations under the discrete image of a measure. -/
theorem integral_comp_eq_ex [DiscreteMeasurableSpace β] {μ : Measure γ} {ν : PMF β} {f : γ → β} (hf : Measurable f)
    (h : μ.map f = ν.toMeasure) (φ : β → ℝ) : ∫ y, φ (f y) ∂μ = ν.expectation φ := by
  rw [← integral_map hf.aemeasurable Measurable.of_discrete.aestronglyMeasurable, h, integral_eq_ex]

end

/-! ## Images of discrete distributions -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_map_eq [MeasurableSpace α] [DiscreteMeasurableSpace α] (μ : PMF α) (g : α → β) {f : β → E}
    (hf : StronglyMeasurable f) : ∫ b, f b ∂(μ.map g).toMeasure = ∫ a, f (g a) ∂μ.toMeasure := by
  rw [← toMeasure_map g μ .of_discrete, integral_map Measurable.of_discrete.aemeasurable hf.aestronglyMeasurable]

theorem ae_map_of_support (μ : PMF α) (g : α → β) {p : β → Prop} (hp : MeasurableSet {b | p b})
    (h : ∀ a ∈ μ.support, p (g a)) : ∀ᵐ b ∂(μ.map g).toMeasure, p b := by
  refine ae_toMeasure _ hp fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := (mem_support_map_iff ..).1 hb
  exact h a ha

/-- Discrete distributions on a countable type, and maps, that depend measurably on a parameter. -/
theorem measurable_toMeasure_map [Countable α] [MeasurableSpace γ] {P : γ → PMF α} {g : γ → α → β}
    (hP : Meas P) (hg : ∀ a, Measurable fun t => g t a) :
    Measurable fun t => ((P t).map (g t)).toMeasure := by
  simpa only [toMeasure_map_eq_mix_dirac] using measurable_mix hP fun a => Measure.measurable_dirac.fun_comp (hg a)

end PMF
