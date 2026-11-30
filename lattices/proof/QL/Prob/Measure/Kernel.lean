/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import QL.Analysis.Measure.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import QL.Tactic.Small

/-! # Families of measures that depend measurably on a parameter -/

public section

open ProbabilityTheory

namespace MeasureTheory.Measure

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {μ ν : Measure α}
  {K : α → Measure β}

theorem map_bind (μ : Measure α) (hK : Measurable K) {f : β → γ} (hf : Measurable f) :
    (μ.bind K).map f = μ.bind fun x => (K x).map f := by
  rw [← bind_dirac_eq_map _ hf, bind_bind hK.aemeasurable (by fun_prop)]
  simp only [bind_dirac_eq_map _ hf]

theorem bind_map (μ : Measure γ) {f : γ → α} (hf : Measurable f) (hK : Measurable K) :
    (μ.map f).bind K = μ.bind fun x => K (f x) := by
  rw [← bind_dirac_eq_map _ hf, bind_bind (by fun_prop) hK.aemeasurable]
  simp only [dirac_bind hK]

theorem isProbabilityMeasure_bind_of_measurable [IsProbabilityMeasure μ] [∀ x, IsProbabilityMeasure (K x)]
    (hK : Measurable K) : IsProbabilityMeasure (μ.bind K) :=
  isProbabilityMeasure_bind hK.aemeasurable (.of_forall ‹_›)

theorem real_bind (μ : Measure α) [∀ x, IsProbabilityMeasure (K x)] (hK : Measurable K) {B : Set β}
    (hB : MeasurableSet B) : (μ.bind K).real B = ∫ x, (K x).real B ∂μ := by
  rw [Measure.real, bind_apply hB hK.aemeasurable,
    ← integral_toReal ((measurable_coe hB).fun_comp hK).aemeasurable (ae_of_all _ fun x => measure_lt_top _ _)]
  rfl

theorem ae_bind_of_ae (hK : Measurable K) {p : β → Prop} (hp : MeasurableSet {b | p b})
    (h : ∀ᵐ t ∂μ, ∀ᵐ b ∂K t, p b) : ∀ᵐ b ∂μ.bind K, p b := ae_comp_of_ae_ae (κ := ⟨K, hK⟩) hp h

theorem integral_bind_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hK : Measurable K) {f : β → E}
    (hf : Integrable f (μ.bind K)) :
    Integrable (fun t => ∫ b, f b ∂K t) μ ∧ ∫ b, f b ∂μ.bind K = ∫ t, ∫ b, f b ∂K t ∂μ :=
  ⟨Integrable.integral_comp (η := ⟨K, hK⟩) (κ := Kernel.const Unit μ) (a := ()) hf,
    Kernel.integral_comp (η := ⟨K, hK⟩) (κ := Kernel.const Unit μ) (a := ()) hf⟩

open scoped ENNReal in
theorem integrable_bind [IsProbabilityMeasure μ] (hK : Measurable K) {f : β → ℝ} (hf : Measurable f)
    (h0 : ∀ y, 0 ≤ f y) {C : ℝ} (h : ∀ t, Integrable f (K t) ∧ ∫ y, f y ∂K t ≤ C) :
    Integrable f (μ.bind K) ∧ ∫ y, f y ∂μ.bind K ≤ C := by
  have le : ∫⁻ y, .ofReal (f y) ∂μ.bind K ≤ .ofReal C := by
    rw [lintegral_bind hK.aemeasurable hf.ennreal_ofReal.aemeasurable]
    refine lintegral_le_const (.of_forall fun t => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (h t).1 (.of_forall h0)]
    exact ENNReal.ofReal_le_ofReal (h t).2
  obtain ⟨t⟩ := nonempty_of_isProbabilityMeasure μ
  exact integrable_and_integral_le hf.aestronglyMeasurable h0 ((integral_nonneg h0).trans (h t).2) le

/-- Independent draws, the first one first. -/
theorem prod_bind (μ : Measure α) (ν : Measure β) [SFinite ν] {L : α × β → Measure γ} (hL : Measurable L) :
    (μ.prod ν).bind L = μ.bind fun a => ν.bind fun b => L (a, b) := by
  rw [Measure.prod, bind_bind Measurable.map_prodMk_left.aemeasurable hL.aemeasurable]
  simp only [bind_map _ measurable_prodMk_left hL]

theorem map_prod_eq_bind (μ : Measure α) (ν : Measure β) [SFinite ν] {f : α × β → γ} (hf : Measurable f) :
    (μ.prod ν).map f = μ.bind fun a => ν.map fun b => f (a, b) := by
  rw [← bind_dirac_eq_map _ hf, prod_bind μ ν (measurable_dirac.fun_comp hf)]
  simp only [bind_dirac_eq_map _ (hf.fun_comp measurable_prodMk_left)]

/-- A map of the first of two independent variables is carried out later. -/
theorem map_map_prod_left {δ : Type*} [MeasurableSpace δ] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f : α → γ} (hf : Measurable f) {g : γ × β → δ} (hg : Measurable g) :
    ((μ.map f).prod ν).map g = (μ.prod ν).map fun x => g (f x.1, x.2) := by
  have push := (hf.measurePreserving μ).prod (.id ν)
  rw [← push.map_eq, map_map hg push.measurable]
  rfl

/-- The same for the second variable. -/
theorem map_map_prod_right {δ : Type*} [MeasurableSpace δ] (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {f : β → γ} (hf : Measurable f) {g : α × γ → δ} (hg : Measurable g) :
    (μ.prod (ν.map f)).map g = (μ.prod ν).map fun x => g (x.1, f x.2) := by
  have push := (MeasurePreserving.id μ).prod (hf.measurePreserving ν)
  rw [← push.map_eq, map_map hg push.measurable]
  rfl

theorem bind_map_comm (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν] {f : α × β → γ} (hf : Measurable f) :
    (ν.bind fun b => μ.map fun a => f (a, b)) = μ.bind fun a => ν.map fun b => f (a, b) := by
  rw [← map_prod_eq_bind μ ν hf, ← prod_swap, map_map hf measurable_swap,
    map_prod_eq_bind ν μ (hf.comp measurable_swap)]
  rfl

/-- If the law of `f (x, y)` for given `y` does not depend on `y`, it is the law of `f (x, y)`. -/
theorem map_prod_eq_of_ae (μ : Measure α) [SFinite μ] (ν : Measure β) [IsProbabilityMeasure ν] {f : α × β → γ}
    (hf : Measurable f) {τ : Measure γ} (h : ∀ᵐ y ∂ν, μ.map (fun x => f (x, y)) = τ) : (μ.prod ν).map f = τ := by
  rw [map_prod_eq_bind μ ν hf, ← bind_map_comm μ ν hf, bind_congr_right h, bind_const, measure_univ, one_smul]

/-! ## Measurability -/

theorem measurable_map_right (ν : Measure β) [SFinite ν] {f : α → β → γ} (hf : Measurable f.uncurry) :
    Measurable fun a => ν.map (f a) := by
  refine measurable_of_measurable_coe _ fun B hB => ?_
  simp only [fun a => map_apply (μ := ν) (hf.of_uncurry_left (x := a)) hB]
  exact measurable_measure_prodMk_left (hf hB)

theorem measurable_integral_left (hK : Measurable K) {f : β → ℝ} (hf : Measurable f) :
    Measurable fun x => ∫ y, f y ∂K x :=
  (hf.stronglyMeasurable.integral_kernel (κ := ⟨K, hK⟩)).measurable

variable [∀ x, IsProbabilityMeasure (K x)]

theorem measurable_map₂ (hK : Measurable K) {f : α → β → γ} (hf : Measurable f.uncurry) :
    Measurable fun x => (K x).map (f x) := by
  have : IsMarkovKernel (⟨K, hK⟩ : Kernel α β) := ⟨‹_›⟩
  refine measurable_of_measurable_coe _ fun s hs => ?_
  simp only [fun a => map_apply (μ := K a) (hf.of_uncurry_left (x := a)) hs]
  exact Kernel.measurable_kernel_prodMk_left (κ := ⟨K, hK⟩) (hf hs)

theorem measurable_bind₂ (hK : Measurable K) {L : α → β → Measure γ} (hL : Measurable L.uncurry) :
    Measurable fun x => (K x).bind (L x) :=
  measurable_join.comp (measurable_map₂ hK hL)

theorem measurable_prod₂ {K' : α → Measure γ} [∀ x, IsProbabilityMeasure (K' x)] (hK : Measurable K)
    (hK' : Measurable K') : Measurable fun x => (K x).prod (K' x) := by
  have second : Measurable fun p : α × β => (K' p.1).map (Prod.mk p.2) :=
    measurable_map₂ (hK'.fun_comp measurable_fst) (by fun_prop)
  simp only [prod_def]
  exact measurable_bind₂ hK second

end MeasureTheory.Measure
