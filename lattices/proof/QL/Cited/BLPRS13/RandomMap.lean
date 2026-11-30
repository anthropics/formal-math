/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Test.Accept
public import QL.Prob.Distance.Measure
import QL.Prob.Measure.Kernel
import QL.Prob.Measure.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import QL.Prob.Measure.Mixture

/-! # Random maps between measurable spaces, and tests that are applied after them -/

public section

namespace QL

open MeasureTheory

variable {α ι X Y Z : Type} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- A random map: a probability measure that depends measurably on the input. -/
structure IsRandom (K : X → Measure Y) : Prop where
  measurable : Measurable K
  prob : ∀ x, IsProbabilityMeasure (K x)

namespace IsRandom

/-- The test `T` applied after the random map `K`. -/
@[expose] noncomputable def after (K : X → Measure Y) (T : Y → ℝ) (x : X) : ℝ := ∫ y, T y ∂K x

variable {K : X → Measure Y}

theorem const (ν : Measure Y) [IsProbabilityMeasure ν] : IsRandom fun _ : X => ν :=
  ⟨measurable_const, fun _ => inferInstance⟩

theorem of_countable [Countable X] [MeasurableSingletonClass X] (h : ∀ x, IsProbabilityMeasure (K x)) : IsRandom K :=
  ⟨measurable_of_countable _, h⟩

theorem comp (h : IsRandom K) {g : Z → X} (hg : Measurable g) : IsRandom fun z => K (g z) :=
  ⟨h.measurable.comp hg, fun _ => h.prob _⟩

theorem isProbabilityMeasure_bind (h : IsRandom K) {μ : Measure X} [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (μ.bind K) :=
  have := h.prob
  Measure.isProbabilityMeasure_bind_of_measurable h.measurable

theorem bind (h : IsRandom K) {K' : Y → Measure Z} (h' : IsRandom K') : IsRandom fun x => (K x).bind K' where
  measurable := (Measure.measurable_bind' h'.measurable).comp h.measurable
  prob x := have := h.prob x; h'.isProbabilityMeasure_bind

theorem map₂ (h : IsRandom K) {f : X → Y → Z} (hf : Measurable f.uncurry) : IsRandom fun x => (K x).map (f x) :=
  have := h.prob
  ⟨Measure.measurable_map₂ h.measurable hf, fun _ => inferInstance⟩

theorem prod (h : IsRandom K) {K' : X → Measure Z} (h' : IsRandom K') : IsRandom fun x => (K x).prod (K' x) :=
  have := h.prob
  have := h'.prob
  ⟨Measure.measurable_prod₂ h.measurable h'.measurable, fun _ => inferInstance⟩

theorem mix [Countable α] {K : α → X → Measure Y} (h : ∀ a, IsRandom (K a)) (c : PMF α) :
    IsRandom fun x => c.mix (K · x) :=
  have := fun a => (h a).prob
  ⟨PMF.measurable_mix (fun _ => measurable_const) fun a => (h a).measurable, fun _ => inferInstance⟩

theorem tv_bind_le (h : IsRandom K) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.bind K).totalVariation (ν.bind K) ≤ μ.totalVariation ν :=
  have := h.prob
  Measure.tv_bind_le μ ν h.measurable

variable [Fintype ι] {K : ι → X → Measure Y}

/-- Random maps that act independently on the entries of a family. -/
theorem pi (h : ∀ i, IsRandom (K i)) : IsRandom fun x : ι → X => Measure.pi fun i => K i (x i) :=
  have := fun i => (h i).prob
  ⟨measurable_measure_pi fun i => (h i).measurable.comp (measurable_pi_apply i), fun _ => inferInstance⟩

theorem pi_bind (h : ∀ i, IsRandom (K i)) (μ : ι → Measure X) [∀ i, IsProbabilityMeasure (μ i)] :
    ((Measure.pi μ).bind fun x => Measure.pi fun i => K i (x i)) = Measure.pi fun i => (μ i).bind (K i) :=
  have := fun i => (h i).prob
  (Measure.pi_bind (fun i => (h i).measurable) μ).symm

/-- Independent samples, each moved by `K` to within `ε` of a sample of `ν`. -/
theorem tv_pi_bind_le {K : X → Measure Y} (h : IsRandom K) {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y}
    [IsProbabilityMeasure ν] {ε : ℝ} (close : (μ.bind K).totalVariation ν ≤ ε) (m : ℕ) :
    ((Measure.pi fun _ : Fin m => μ).bind fun x => Measure.pi fun i => K (x i)).totalVariation (.pi fun _ => ν) ≤
      m * ε := by
  have := h.isProbabilityMeasure_bind (μ := μ)
  rw [pi_bind fun _ => h]
  calc _ ≤ ∑ _ : Fin m, (μ.bind K).totalVariation ν := Measure.tv_pi_le ..
    _ ≤ m * ε := by simpa using mul_le_mul_of_nonneg_left close m.cast_nonneg

end IsRandom

namespace IsAcceptanceFunction

open IsRandom (after)

variable {K : X → Measure Y} {T : Y → ℝ}

protected theorem after (hT : IsAcceptanceFunction T) (h : IsRandom K) : IsAcceptanceFunction (after K T) :=
  have := h.prob
  hT.integral_left h.measurable

theorem integral_after (hT : IsAcceptanceFunction T) (h : IsRandom K) {μ : Measure X} [IsProbabilityMeasure μ] :
    ∫ x, after K T x ∂μ = ∫ y, T y ∂μ.bind K :=
  have := h.prob
  (hT.integral_bind μ h.measurable).symm

theorem after_bind {K' : Y → Measure Z} {T : Z → ℝ} (hT : IsAcceptanceFunction T) (h : IsRandom K)
    (h' : IsRandom K') :
    after (fun x => (K x).bind K') T = after K (after K' T) :=
  funext fun x => have := h.prob x; (hT.integral_after h').symm

theorem after_mix {K : α → X → Measure Y} (hT : IsAcceptanceFunction T) (h : ∀ a, IsRandom (K a)) (c : PMF α)
    (x : X) :
    after (fun x => c.mix (K · x)) T x = c.expectation fun a => after (K a) T x :=
  have := fun a => (h a).prob x
  hT.integral_mix c _

end IsAcceptanceFunction

end QL
