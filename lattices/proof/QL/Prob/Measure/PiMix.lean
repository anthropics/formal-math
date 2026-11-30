/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Mixture
import QL.Prob.Measure.Pi
public import QL.Prob.Pmf.Pi
import QL.Prob.Pmf.Indep
import QL.Prob.Measure.Mixture
import QL.Comb.Sums
public import PaperDetails.Common.Mixtures

/-! # Products of mixtures -/

public section

namespace MeasureTheory

variable {α Y ι : Type} [MeasurableSpace Y] [Fintype ι]

/-- Independent mixtures: all choices may be made first. -/
theorem pi_mix [Countable α] (c : ι → PMF α) (K : ι → α → Measure Y) [∀ i a, IsProbabilityMeasure (K i a)] :
    (Measure.pi fun i => (c i).mix (K i)) = (PMF.pi c).mix fun a => Measure.pi fun i => K i (a i) := by
  let _ : MeasurableSpace α := ⊤
  have : MeasurableSingletonClass α := ⟨fun _ => trivial⟩
  have swap := Measure.pi_bind (fun i => measurable_of_countable (K i)) fun i => (c i).toMeasure
  simpa only [PMF.toMeasure_bind _ (measurable_of_countable _), ← PMF.toMeasure_pi] using swap

/-- The choice in one factor of a product may be made first. -/
theorem pi_eq_mix_update [DecidableEq ι] {μ : ι → Measure Y} [∀ i, IsProbabilityMeasure (μ i)] {c : PMF α}
    {K : α → Measure Y} [∀ a, IsProbabilityMeasure (K a)] {j : ι} (h : μ j = c.mix K) :
    Measure.pi μ = c.mix fun a => Measure.pi (Function.update μ j (K a)) := by
  refine Measure.pi_eq fun s hs => ?_
  simp only [PMF.mix_apply _ _ (MeasurableSet.univ_pi hs), Measure.pi_pi,
    Finset.prod_apply_update fun i (ν : Measure Y) => ν (s i), PMF.tsum_mul_mul_const]
  rw [← PMF.mix_apply _ _ (hs j), ← h, Finset.mul_prod_erase _ (fun i => μ i (s i)) (Finset.mem_univ j)]

end MeasureTheory
