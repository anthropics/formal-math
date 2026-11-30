/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.ToMeasure
public import QL.Prob.Pmf.Tv

/-! # Discrete laws that depend measurably on a parameter -/

public section

open MeasureTheory

namespace PMF

variable {X X' α β : Type*} [MeasurableSpace X] [MeasurableSpace X']

/-- The weights depend measurably on `x`. -/
@[expose] def Meas (K : X → PMF α) : Prop := ∀ a, Measurable fun x => K x a

theorem Meas.const (μ : PMF α) : Meas fun _ : X => μ := fun _ => measurable_const

theorem Meas.comp {K : X → PMF α} (h : Meas K) {f : X' → X} (hf : Measurable f) : Meas fun x => K (f x) :=
  fun a => (h a).comp hf

theorem Meas.bind [Countable α] {K : X → PMF α} {K' : X → α → PMF β} (h : Meas K) (h' : ∀ a, Meas (K' · a)) :
    Meas fun x => (K x).bind (K' x) :=
  fun b => .tsum fun a => (h a).mul (h' a b)

/-- A law that depends on `x` through a function with countably many values. -/
theorem Meas.of_fibers [Countable α] {f : X → α} (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (K : α → PMF β) :
    Meas fun x => K (f x) := fun b =>
  letI : MeasurableSpace α := ⊤
  (measurable_from_top (f := (K · b))).comp (measurable_to_countable' hf)

theorem Meas.pi {ι : Type*} [Fintype ι] {K : ι → X → PMF α} (h : ∀ i, Meas (K i)) : Meas fun x => PMF.pi (K · x) :=
  fun a => Finset.measurable_prod _ fun i _ => h i (a i)

open ENNReal in
theorem Meas.weighted [Countable α] {w : X → α → ℝ≥0∞} (h : ∀ a, Measurable (w · a)) (d : α) :
    Meas fun x => PMF.weighted (w x) d := fun a => by
  have mass : Measurable fun x => tsum (w x) := .tsum h
  have formula (x) : PMF.weighted (w x) d a =
      if tsum (w x) ≠ 0 ∧ tsum (w x) ≠ ∞ then w x a * (tsum (w x))⁻¹ else PMF.pure d a := by
    unfold PMF.weighted
    split_ifs <;> rfl
  simp only [formula]
  exact .ite ((mass (.singleton 0)).compl.inter (mass (.singleton ∞)).compl) ((h a).mul mass.inv) measurable_const

theorem Meas.outer [Countable α] {K : X → PMF α} (h : Meas K) (A : Set α) :
    Measurable fun x => (K x).toOuterMeasure A := by
  simp only [toOuterMeasure_apply]
  exact .tsum fun a => by by_cases ha : a ∈ A <;> simp [ha, h a]

theorem Meas.pr [Countable α] {K : X → PMF α} (h : Meas K) (A : Set α) : Measurable fun x => (K x).prob A :=
  (h.outer A).ennreal_toReal

theorem Meas.tv [Countable α] {K K' : X → PMF α} (h : Meas K) (h' : Meas K') :
    Measurable fun x => (K x).totalVariation (K' x) :=
  measurable_const.mul (.tsum fun a => continuous_abs.measurable.comp ((h a).ennreal_toReal.sub (h' a).ennreal_toReal))

theorem Meas.toMeasure [Countable α] [MeasurableSpace α] {K : X → PMF α} (h : Meas K) :
    Measurable fun x => (K x).toMeasure :=
  Measure.measurable_of_measurable_coe _ fun A hA => by
    simpa only [toMeasure_apply_eq_toOuterMeasure_apply _ hA] using h.outer A

end PMF
