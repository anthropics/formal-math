/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Laws.Avg
public import QL.Prob.Distance.Measure
import QL.Prob.Pmf.Pi
import QL.Prob.Measure.Mixture
import QL.Prob.Measure.Kernel

/-! # The law of a discrete function of a sample from a measure -/

public section

namespace QL

section
variable {α : Type}

open Classical in
/-- The distribution of `f x` for `x` drawn from `μ`, if the masses of the values add up to one (else a point mass). -/
@[expose] noncomputable def discreteImage {X : Type} [MeasurableSpace X] [Nonempty α] (μ : MeasureTheory.Measure X) (f : X → α) :
    PMF α :=
  if h : HasSum (fun a => μ (f ⁻¹' {a})) 1 then ⟨_, h⟩ else .pure (Classical.arbitrary α)

end

open MeasureTheory

variable {X α : Type} [MeasurableSpace X] [Nonempty α] [Countable α] {μ ν : Measure X} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

theorem discreteImage_apply {f : X → α} (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (a : α) :
    discreteImage μ f a = μ (f ⁻¹' {a}) := by
  have h : HasSum (fun a => μ (f ⁻¹' {a})) 1 := by
    rw [ENNReal.summable.hasSum_iff, ← measure_iUnion (fun a b hab => (Set.disjoint_singleton.2 hab).preimage f) hf,
      ← Set.preimage_iUnion, Set.iUnion_of_singleton, Set.preimage_univ, measure_univ]
  exact congrArg (fun p : PMF α => p a) (dite_eq_left h)

theorem toMeasure_discreteImage [MeasurableSpace α] [MeasurableSingletonClass α] {f : X → α} (hf : Measurable f) :
    (discreteImage μ f).toMeasure = μ.map f :=
  Measure.ext_of_singleton fun a => by
    rw [PMF.toMeasure_apply_singleton _ _ (.singleton a), discreteImage_apply fun a => hf (.singleton a),
      Measure.map_apply hf (.singleton a)]

/-- The rules below are those of `PMF.avg`. -/
theorem discreteImage_eq_avg {f : X → α} (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) :
    discreteImage μ f = .avg μ fun x => .pure (f x) := by
  classical
  ext a
  rw [discreteImage_apply hf, PMF.avg_apply _ (.of_fibers hf _), ← lintegral_indicator_one (hf a)]
  exact lintegral_congr fun x => by simp [Set.indicator_apply, eq_comm]

theorem bind_discreteImage {β : Type} [Nonempty β] [Countable β] {f : X → α} (hf : ∀ a, MeasurableSet (f ⁻¹' {a}))
    (g : α → PMF β) : (discreteImage μ f).bind g = .avg μ fun x => g (f x) := by
  simp only [discreteImage_eq_avg hf, PMF.avg_bind _ (.of_fibers hf _), PMF.pure_bind]

theorem measurable_discreteImage {T : Type} [MeasurableSpace T] {μ : T → Measure X} (hμ : Measurable μ)
    (prob : ∀ t, IsProbabilityMeasure (μ t)) {f : X → α} (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) :
    PMF.Meas fun t => discreteImage (μ t) f := by
  simpa only [discreteImage_eq_avg hf] using (PMF.Meas.of_fibers hf _).avg_left hμ

/-- What is seen of a mixture. -/
theorem discreteImage_bind {T : Type} [MeasurableSpace T] (ν : Measure T) [IsProbabilityMeasure ν] {μ : T → Measure X}
    (hμ : Measurable μ) (prob : ∀ t, IsProbabilityMeasure (μ t)) {f : X → α} (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) :
    discreteImage (ν.bind μ) f = .avg ν fun t => discreteImage (μ t) f := by
  have := Measure.isProbabilityMeasure_bind_of_measurable (μ := ν) hμ
  simp only [discreteImage_eq_avg hf, PMF.avg_bind_measure ν hμ (.of_fibers hf _)]

theorem pr_discreteImage {f : X → α} (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) (A : Set α) :
    (discreteImage μ f).prob A = μ.real (f ⁻¹' A) := by
  let : MeasurableSpace α := ⊤
  have meas : Measurable f := measurable_to_countable' hf
  rw [← PMF.real_toMeasure _ .of_discrete, toMeasure_discreteImage meas, map_measureReal_apply meas .of_discrete]

theorem discreteImage_map {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] {g : Y → X}
    (hg : Measurable g) {f : X → α} (hf : ∀ a, MeasurableSet (f ⁻¹' {a})) :
    discreteImage (μ.map g) f = discreteImage μ fun y => f (g y) := by
  rw [discreteImage_eq_avg hf, PMF.avg_map_measure μ hg (.of_fibers hf _),
    discreteImage_eq_avg (f := fun y => f (g y)) fun a => hg (hf a)]

end QL
