/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tactic.Small
import QL.Prob.Measure.Kernel
import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Probability.Distributions.Uniform
public import PaperDetails.Common.Mixtures

/-! # Statistical distance of measures -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

variable {α β : Type*}

namespace MeasureTheory.Measure

variable [MeasurableSpace α] [MeasurableSpace β]
  (μ ν κ : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ]
  {B : Set α} {ε : ℝ}

private theorem abs_real_sub_le_one (B : Set α) : |μ.real B - ν.real B| ≤ 1 :=
  (abs_sub_le_of_le_of_le measureReal_nonneg measureReal_le_one measureReal_nonneg measureReal_le_one).trans_eq
    (sub_zero 1)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
private theorem tv_le (h : ∀ B, MeasurableSet B → |μ.real B - ν.real B| ≤ ε) : μ.totalVariation ν ≤ ε :=
  haveI : Nonempty {B : Set α // MeasurableSet B} := ⟨⟨∅, .empty⟩⟩
  ciSup_le fun B => h B B.2

theorem abs_real_sub_le_tv (hB : MeasurableSet B) : |μ.real B - ν.real B| ≤ μ.totalVariation ν :=
  le_ciSup (f := fun B : {B : Set α // MeasurableSet B} => |μ.real B - ν.real B|)
    ⟨1, by rintro _ ⟨B, rfl⟩; exact abs_real_sub_le_one μ ν B⟩ ⟨B, hB⟩

theorem real_le_add_tv (hB : MeasurableSet B) : μ.real B ≤ ν.real B + μ.totalVariation ν := by
  linarith [(abs_le.1 (abs_real_sub_le_tv μ ν hB)).2]

theorem tv_nonneg : 0 ≤ μ.totalVariation ν := (abs_nonneg _).trans (abs_real_sub_le_tv μ ν .empty)

omit [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] in
theorem tv_comm : μ.totalVariation ν = ν.totalVariation μ := by
  simp only [totalVariation, abs_sub_comm]

omit [IsProbabilityMeasure μ] in
@[simp] theorem tv_self : μ.totalVariation μ = 0 := by
  simp [totalVariation]

theorem tv_le_one : μ.totalVariation ν ≤ 1 := tv_le μ ν fun B _ => abs_real_sub_le_one μ ν B

theorem tv_triangle : μ.totalVariation κ ≤ μ.totalVariation ν + ν.totalVariation κ :=
  tv_le μ κ fun _ hB => (abs_sub_le _ _ _).trans (add_le_add (abs_real_sub_le_tv μ ν hB) (abs_real_sub_le_tv ν κ hB))

/-- One-sided bounds suffice. -/
theorem tv_le_of_real_le (h : ∀ B, MeasurableSet B → μ.real B ≤ ν.real B + ε) : μ.totalVariation ν ≤ ε := by
  refine tv_le μ ν fun B hB => abs_le.2 ⟨?_, by linarith [h B hB]⟩
  have := h Bᶜ hB.compl
  rw [probReal_compl_eq_one_sub hB, probReal_compl_eq_one_sub hB] at this
  linarith

/-- An event and its complement are weighed together. -/
private theorem tv_le_of_add_compl
    (h : ∀ B, MeasurableSet B → μ.real B + ν.real Bᶜ ≤ ν.real B + μ.real Bᶜ + 2 * ε) : μ.totalVariation ν ≤ ε :=
  tv_le_of_real_le μ ν fun B hB => by
    linarith [h B hB, probReal_compl_eq_one_sub (μ := μ) hB, probReal_compl_eq_one_sub (μ := ν) hB]

theorem tv_le_of_mul_real_le (h : ∀ B, MeasurableSet B → (1 - ε) * μ.real B ≤ ν.real B) : μ.totalVariation ν ≤ ε := by
  have hε : 0 ≤ ε := by simpa using h .univ .univ
  exact tv_le_of_real_le μ ν fun B hB => by nlinarith [h B hB, measureReal_le_one (μ := μ) (s := B)]

/-- A law between `(1 - ε) ν` and `(1 + ε) ν`. -/
theorem tv_le_half (h : ∀ B, MeasurableSet B → μ B ∈ Set.Icc (.ofReal (1 - ε) * ν B) (.ofReal (1 + ε) * ν B)) :
    μ.totalVariation ν ≤ ε / 2 := by
  have hε : 0 ≤ ε := by simpa using (h .univ .univ).2
  refine tv_le_of_add_compl μ ν fun B hB => ?_
  have upper := ENNReal.toReal_mono (by finiteness) (h B hB).2
  have lower := ENNReal.toReal_mono (by finiteness) (h Bᶜ hB.compl).1
  rw [ENNReal.toReal_ofReal_mul _ _ (by positivity), ← Measure.real, ← Measure.real] at upper
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal', ← Measure.real, ← Measure.real] at lower
  have total : ε * (ν.real B + ν.real Bᶜ) = ε := by rw [probReal_add_probReal_compl hB, mul_one]
  linarith [mul_le_mul_of_nonneg_right (le_max_left (1 - ε) 0) (measureReal_nonneg (μ := ν) (s := Bᶜ))]

private theorem integrableOn_real_le (f : α → ℝ) :
    IntegrableOn (fun t => μ.real {a | t ≤ f a}) (Set.Ioc 0 1) := by
  refine Measure.integrableOn_of_bounded (M := 1) (by simp) (Antitone.measurable fun s t hst => ?_).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  · exact measureReal_mono fun a ha => hst.trans ha
  · rw [Real.norm_of_nonneg measureReal_nonneg]
    exact measureReal_le_one

/-- An inequality `μ ≤ c ν + ε` for all events passes to functions with values in `[0, 1]`. -/
theorem integral_le_of_real_le {c : ℝ} (h : ∀ B, MeasurableSet B → μ.real B ≤ c * ν.real B + ε)
    {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    ∫ x, f x ∂μ ≤ c * ∫ x, f x ∂ν + ε := by
  have int (ρ : Measure α) [IsProbabilityMeasure ρ] : Integrable f ρ :=
    .of_mem_Icc 0 1 hf.aemeasurable (ae_of_all _ fun x => ⟨h0 x, h1 x⟩)
  rw [(int μ).integral_eq_integral_Ioc_meas_le (ae_of_all _ h0) (ae_of_all _ h1),
    (int ν).integral_eq_integral_Ioc_meas_le (ae_of_all _ h0) (ae_of_all _ h1)]
  have hν := (integrableOn_real_le ν f).const_mul c
  have hε : IntegrableOn (fun _ : ℝ => ε) (Set.Ioc 0 1) := integrableOn_const (by simp)
  refine (integral_mono (integrableOn_real_le μ f) (hν.add hε) fun t =>
    h _ (measurableSet_le measurable_const hf)).trans_eq ?_
  rw [integral_add' hν hε, integral_const_mul]
  simp

theorem abs_integral_sub_le_tv {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ μ.totalVariation ν := by
  have h := integral_le_of_real_le (c := 1) μ ν (fun B hB => by simpa using real_le_add_tv μ ν hB) hf h0 h1
  have h' := integral_le_of_real_le (c := 1) ν μ (fun B hB => by simpa using real_le_add_tv ν μ hB) hf h0 h1
  rw [tv_comm] at h'
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem lintegral_le_add_tv {f : α → ℝ≥0∞} (hf : Measurable f) (h : ∀ x, f x ≤ 1) :
    ∫⁻ x, f x ∂μ ≤ ∫⁻ x, f x ∂ν + .ofReal (μ.totalVariation ν) := by
  have as_integral (μ : Measure α) [IsProbabilityMeasure μ] : ∫⁻ x, f x ∂μ = .ofReal (∫ x, (f x).toReal ∂μ) := by
    rw [integral_toReal hf.aemeasurable (.of_forall fun x => (h x).trans_lt ENNReal.one_lt_top),
      ENNReal.ofReal_toReal ((lintegral_mono h).trans_lt (by simp)).ne]
  have := μ.abs_integral_sub_le_tv ν hf.ennreal_toReal (fun _ => ENNReal.toReal_nonneg) fun x =>
    ENNReal.toReal_mono ENNReal.one_ne_top (h x)
  rw [as_integral μ, as_integral ν]
  exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.1 (le_of_abs_le this))).trans ENNReal.ofReal_add_le

theorem tv_map_le {f : α → β} (hf : Measurable f) : (μ.map f).totalVariation (ν.map f) ≤ μ.totalVariation ν := by
  refine tv_le _ _ fun B hB => ?_
  rw [map_measureReal_apply hf hB, map_measureReal_apply hf hB]
  exact abs_real_sub_le_tv μ ν (hf hB)

/-- Two functions of one variable. -/
theorem tv_map_map_le {f g : α → β} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).totalVariation (μ.map g) ≤ μ.real {x | f x ≠ g x} := by
  refine tv_le_of_real_le _ _ fun B hB => ?_
  rw [map_measureReal_apply hf hB, map_measureReal_apply hg hB]
  refine (measureReal_mono fun x hx => ?_).trans (measureReal_union_le ..)
  exact or_iff_not_imp_right.2 fun same => Set.mem_of_eq_of_mem (not_not.1 same).symm (s := B) hx

section Bind

variable {K K' : α → Measure β} [∀ x, IsProbabilityMeasure (K x)] [∀ x, IsProbabilityMeasure (K' x)]

/-- A Markov kernel does not increase the distance. -/
theorem tv_bind_le (hK : Measurable K) : (μ.bind K).totalVariation (ν.bind K) ≤ μ.totalVariation ν :=
  tv_le _ _ fun B hB => by
    rw [real_bind μ hK hB, real_bind ν hK hB]
    exact abs_integral_sub_le_tv μ ν ((measurable_coe hB).comp hK).ennreal_toReal (fun _ => measureReal_nonneg)
      fun _ => measureReal_le_one

omit [IsProbabilityMeasure μ] in
/-- Two mixtures with the same weights. -/
theorem tv_bind_bind_le_integral [IsFiniteMeasure μ] (hK : Measurable K) (hK' : Measurable K') {δ : α → ℝ}
    (hδ : Integrable δ μ) (h : ∀ᵐ x ∂μ, (K x).totalVariation (K' x) ≤ δ x) :
    (μ.bind K).totalVariation (μ.bind K') ≤ ∫ x, δ x ∂μ := by
  refine tv_le _ _ fun B hB => ?_
  have int {K : α → Measure β} [∀ x, IsProbabilityMeasure (K x)] (hK : Measurable K) :
      Integrable (fun x => (K x).real B) μ := .of_mem_Icc 0 1 ((measurable_coe hB).comp hK).ennreal_toReal.aemeasurable
    (ae_of_all _ fun _ => ⟨measureReal_nonneg, measureReal_le_one⟩)
  rw [real_bind μ hK hB, real_bind μ hK' hB, ← integral_sub (int hK) (int hK')]
  exact abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hδ
    (h.mono fun _ => (abs_real_sub_le_tv _ _ hB).trans))

/-- Two kernels that are close at almost every point. -/
theorem tv_bind_bind_le (hK : Measurable K) (hK' : Measurable K') (h : ∀ᵐ x ∂μ, (K x).totalVariation (K' x) ≤ ε) :
    (μ.bind K).totalVariation (μ.bind K') ≤ ε := by
  simpa using tv_bind_bind_le_integral μ hK hK' (integrable_const ε) h

end Bind

theorem tv_prod_le (μ' ν' : Measure β) [IsProbabilityMeasure μ'] [IsProbabilityMeasure ν'] :
    (μ.prod μ').totalVariation (ν.prod ν') ≤ μ.totalVariation ν + μ'.totalVariation ν' :=
  (tv_triangle _ (ν.prod μ') _).trans (add_le_add (prod_def μ μ' ▸ prod_def ν μ' ▸ tv_bind_le μ ν .map_prodMk_left)
    (prod_def ν μ' ▸ prod_def ν ν' ▸ tv_bind_bind_le ν .map_prodMk_left .map_prodMk_left
      (ae_of_all _ fun _ => tv_map_le _ _ measurable_prodMk_left)))

private theorem tv_pi_fin_le : ∀ {n : ℕ} {X : Fin n → Type u} [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)],
    (Measure.pi μ).totalVariation (Measure.pi ν) ≤ ∑ i, (μ i).totalVariation (ν i)
  | 0, _, _, μ, ν, _, _ => by rw [Subsingleton.elim μ ν]; simp
  | n + 1, _, _, μ, ν, _, _ => by
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq, ← (measurePreserving_piFinSuccAbove ν 0).symm.map_eq,
      Fin.sum_univ_succAbove _ 0]
    exact (tv_map_le _ _ (MeasurableEquiv.measurable _)).trans
      ((tv_prod_le _ _ _ _).trans (add_le_add_right (tv_pi_fin_le _ _) _))

/-- The distance of product distributions is at most the sum of the distances of the factors. -/
theorem tv_pi_le {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (μ ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi μ).totalVariation (Measure.pi ν) ≤ ∑ i, (μ i).totalVariation (ν i) := by
  let e := (Fintype.equivFin ι).symm
  rw [← (measurePreserving_piCongrLeft μ e).map_eq, ← (measurePreserving_piCongrLeft ν e).map_eq, ← e.sum_comp]
  exact (tv_map_le _ _ (MeasurableEquiv.measurable _)).trans (tv_pi_fin_le _ _)

variable {μ ν}

/-- Two laws that lie between two measures of nearly the same mass are close. -/
theorem tv_le_of_mem_Icc {lower upper : Measure α} (hμ : μ ∈ Set.Icc lower upper)
    (hν : ν ∈ Set.Icc lower upper) (hε : 0 ≤ ε) (h : upper .univ ≤ lower .univ + .ofReal (2 * ε)) :
    μ.totalVariation ν ≤ ε := by
  refine tv_le_of_add_compl _ _ fun B hB => ?_
  have masses : μ B + ν Bᶜ ≤ ν B + μ Bᶜ + .ofReal (2 * ε) :=
    calc μ B + ν Bᶜ ≤ upper B + upper Bᶜ := add_le_add (hμ.2 B) (hν.2 Bᶜ)
      _ ≤ lower B + lower Bᶜ + .ofReal (2 * ε) := by rwa [measure_add_measure_compl hB, measure_add_measure_compl hB]
      _ ≤ ν B + μ Bᶜ + .ofReal (2 * ε) := by gcongr; exacts [hν.1, hμ.1]
  simpa (disch := finiteness) only [Measure.real, ENNReal.toReal_add, ENNReal.toReal_ofReal] using
    ENNReal.toReal_mono (by finiteness) masses

/-- Both steps are close. -/
theorem tv_bind_bind_le_add {K K' : α → Measure β}
    [∀ x, IsProbabilityMeasure (K x)] [∀ x, IsProbabilityMeasure (K' x)] (hK : Measurable K) (hK' : Measurable K')
    {a b : ℝ} (first : μ.totalVariation ν ≤ a) (second : ∀ x, (K x).totalVariation (K' x) ≤ b) :
    (μ.bind K).totalVariation (ν.bind K') ≤ a + b := by
  have := isProbabilityMeasure_bind_of_measurable (μ := μ) hK
  have := isProbabilityMeasure_bind_of_measurable (μ := μ) hK'
  have := isProbabilityMeasure_bind_of_measurable (μ := ν) hK'
  linarith [tv_triangle (μ.bind K) (μ.bind K') (ν.bind K'), tv_bind_bind_le μ hK hK' (.of_forall second),
    tv_bind_le μ ν hK']

end MeasureTheory.Measure
