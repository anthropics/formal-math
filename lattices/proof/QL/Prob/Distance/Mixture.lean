/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Distance.Measure
public import QL.Prob.Measure.Mixture

/-! # Statistical distance of discrete laws as measures, and of mixtures -/

public section

open MeasureTheory

variable {α β : Type*}

namespace PMF

variable [MeasurableSpace β] (μ ν : PMF α) (K K' : α → Measure β) {ε : ℝ}

/-- The distance of discrete distributions is the distance of their measures. -/
theorem tv_toMeasure [MeasurableSingletonClass β] (μ ν : PMF β) :
    μ.toMeasure.totalVariation ν.toMeasure = μ.totalVariation ν := by
  refine le_antisymm (Measure.tv_le_of_real_le _ _ fun B hB => ?_) (tv_le_of_pr _ _ fun B => ?_)
  · simpa only [real_toMeasure _ hB] using pr_le_add_tv μ ν B
  have countable := (μ.support_countable.mono (Set.inter_subset_right (s := B))).measurableSet
  have near := Measure.real_le_add_tv μ.toMeasure ν.toMeasure countable
  rw [real_toMeasure _ countable, real_toMeasure _ countable] at near
  exact (pr_le_of_support fun _ ha hB => Set.mem_inter hB ha).trans (near.trans (by grw [Set.inter_subset_left]))

theorem tv_mix_le [∀ a, IsProbabilityMeasure (K a)] : (μ.mix K).totalVariation (ν.mix K) ≤ μ.totalVariation ν := by
  let : MeasurableSpace α := ⊤
  rw [← toMeasure_bind _ measurable_from_top, ← toMeasure_bind _ measurable_from_top, ← tv_toMeasure μ ν]
  exact Measure.tv_bind_le _ _ measurable_from_top

theorem tv_mix_mix_le_ex [∀ a, IsProbabilityMeasure (K a)] [∀ a, IsProbabilityMeasure (K' a)] {f : α → ℝ}
    (h : ∀ a ∈ μ.support, (K a).totalVariation (K' a) ≤ f a) (hf : μ.HasEx f := by bdd) :
    (μ.mix K).totalVariation (μ.mix K') ≤ μ.expectation f := by
  let : MeasurableSpace α := ⊤
  rw [← toMeasure_bind _ measurable_from_top, ← toMeasure_bind _ measurable_from_top, ← integral_eq_ex]
  exact Measure.tv_bind_bind_le_integral _ measurable_from_top measurable_from_top (μ.integrable_iff_summable.2 hf)
    (μ.ae_of_support h)

theorem tv_mix_mix_le [∀ a, IsProbabilityMeasure (K a)] [∀ a, IsProbabilityMeasure (K' a)]
    (h : ∀ a, (K a).totalVariation (K' a) ≤ ε) : (μ.mix K).totalVariation (μ.mix K') ≤ ε :=
  (tv_mix_mix_le_ex μ K K' fun a _ => h a).trans_eq (μ.ex_const ε)

variable {μ K K'} in
/-- Mixtures whose components are close outside a set `S` of choices. -/
theorem tv_mix_mix_le_add_pr [∀ a, IsProbabilityMeasure (K a)] [∀ a, IsProbabilityMeasure (K' a)] {S : Set α}
    (hε : 0 ≤ ε) (h : ∀ a ∈ μ.support, a ∉ S → (K a).totalVariation (K' a) ≤ ε) :
    (μ.mix K).totalVariation (μ.mix K') ≤ ε + μ.prob S :=
  have mem (a) : (K a).totalVariation (K' a) ∈ Set.Icc 0 1 := ⟨Measure.tv_nonneg .., Measure.tv_le_one ..⟩
  (tv_mix_mix_le_ex μ K K' fun _ _ => le_rfl).trans (ex_le_add_pr (fun a => (mem a).2) hε h)

end PMF
