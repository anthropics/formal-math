/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Uniform
import QL.Prob.Pmf.Indep

/-! # Samples `(a, f a + e)` with a uniform point `a` and an error `e` -/

public section

namespace QL

open MeasureTheory

/-- Of the samples `(a, f a + e)`, some error is large or the first components lie in `B`. -/
theorem real_noisy_or_mem_le {m : ℕ} {A T : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [NormedAddCommGroup T] [MeasurableSpace T] [MeasurableAdd T] [OpensMeasurableSpace T]
    (ψ : Measure T) [IsProbabilityMeasure ψ] (f : A → T) (ρ : ℝ) (B : Set (Fin m → A)) :
    (Measure.pi fun _ : Fin m => ((uniformLaw A).toMeasure.prod ψ).map fun p => (p.1, f p.1 + p.2)).real
      {y | (∃ i, ρ ≤ ‖(y i).2 - f (y i).1‖) ∨ (fun i => (y i).1) ∈ B} ≤
        m * ψ.real {e | ρ ≤ ‖e‖} + (uniformLaw _).prob B := by
  have shift : Measurable fun p : A × T => (p.1, f p.1 + p.2) :=
    measurable_from_prod_countable_right fun a => measurable_const.prodMk (measurable_const_add (f a))
  have error : Measurable fun p : A × T => p.2 - f p.1 :=
    measurable_from_prod_countable_right fun a => by simpa only [sub_eq_add_neg] using measurable_add_const (-f a)
  set ν := ((uniformLaw A).toMeasure.prod ψ).map fun p => (p.1, f p.1 + p.2)
  have fst : MeasurePreserving Prod.fst ν (uniformLaw A).toMeasure :=
    ⟨measurable_fst, (Measure.map_map measurable_fst shift).trans measurePreserving_fst.map_eq⟩
  have snd : MeasurePreserving (fun p => p.2 - f p.1) ν ψ :=
    ⟨error, (Measure.map_map error shift).trans (by simp [Function.comp_def])⟩
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff shift.aemeasurable).2 inferInstance
  rw [Set.ofPred_or, Set.ofPred_exists]
  refine (measureReal_union_le ..).trans (add_le_add ((measureReal_iUnion_fintype_le _).trans_eq ?_) (le_of_eq ?_))
  · refine (Finset.sum_eq_card_nsmul fun i _ => ?_).trans (by rw [Finset.card_fin, nsmul_eq_mul])
    exact (snd.comp (measurePreserving_eval (fun _ => ν) i)).measureReal_preimage
      (measurableSet_le measurable_const measurable_norm).nullMeasurableSet
  · rw [← PMF.real_toMeasure _ .of_discrete, ← PMF.pi_uniform, PMF.toMeasure_pi]
    exact (measurePreserving_pi _ _ fun _ => fst).measureReal_preimage (s := B)
      (.of_discrete : MeasurableSet B).nullMeasurableSet

end QL
