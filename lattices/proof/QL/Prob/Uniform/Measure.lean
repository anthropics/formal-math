/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Matrix.Measurable
public import QL.Tactic.Small

/-! # Uniform measures on finite sets -/

public section

namespace QL

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β]

theorem uniformOn_map_bijOn [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] {f : α → β} {s : Set α} {t : Set β}
    (h : Set.BijOn f s t) : (uniformOn s).map f = uniformOn t := by
  ext A hA
  rw [Measure.map_apply .of_discrete hA, uniformOn, uniformOn, cond_apply .of_discrete, cond_apply .of_discrete]
  simp only [Measure.count_apply (MeasurableSet.of_discrete)]
  rw [← h.image_eq, h.injOn.encard_image, ← Set.image_inter_preimage, (h.injOn.mono Set.inter_subset_left).encard_image]

theorem uniformOn_map_bijective [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] {f : α → β}
    (h : f.Bijective) : (uniformOn Set.univ).map f = uniformOn Set.univ :=
  uniformOn_map_bijOn (Set.bijOn_univ.2 h)

theorem ae_mem_uniformOn [DiscreteMeasurableSpace α] (s : Set α) : ∀ᵐ a ∂uniformOn s, a ∈ s :=
  ae_cond_mem .of_discrete

theorem uniformOn_singleton_eq [DiscreteMeasurableSpace α] (a : α) : uniformOn {a} = Measure.dirac a := by
  classical
  ext A hA
  rw [uniformOn_singleton, Measure.dirac_apply' _ hA, Set.indicator_apply, Pi.one_apply]

theorem uniformOn_prod [Finite α] [Finite β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] (s : Set α)
    (t : Set β) : (uniformOn s).prod (uniformOn t) = uniformOn (s ×ˢ t) := by
  refine Measure.prod_eq fun A B _ _ => ?_
  simp only [uniformOn, cond_apply MeasurableSet.of_discrete, Measure.count_apply MeasurableSet.of_discrete,
    Set.prod_inter_prod, Set.encard_prod, ENat.toENNReal_mul]
  rw [ENNReal.mul_inv (.inr (by simp [t.toFinite])) (.inl (by simp [s.toFinite]))]
  ring

theorem uniformOn_real [Finite α] [MeasurableSingletonClass α] (S T : Set α) :
    (uniformOn S).real T = Nat.card ↥(S ∩ T) / Nat.card S := by
  rw [Measure.real, uniformOn, cond_apply S.toFinite.measurableSet, Measure.count_apply S.toFinite.measurableSet,
    Measure.count_apply (S ∩ T).toFinite.measurableSet]
  simp [div_eq_inv_mul, ← Set.coe_ncard_eq_encard]

theorem toMeasure_uniform [Fintype α] [Nonempty α] [DiscreteMeasurableSpace α] :
    (PMF.uniformOfFintype α).toMeasure = uniformOn Set.univ := by
  refine Measure.ext_of_singleton fun a => ?_
  rw [PMF.toMeasure_apply_singleton _ _ .of_discrete]
  simp [uniformOn_univ]

/-- A distribution on a finite set that gives the same mass to all points is uniform. -/
theorem _root_.MeasureTheory.Measure.eq_uniformOn_univ (ν : Measure α) [IsProbabilityMeasure ν] [Finite α]
    [DiscreteMeasurableSpace α] (h : ∀ a b, ν {a} = ν {b}) : ν = uniformOn Set.univ := by
  have := Fintype.ofFinite α
  refine Measure.ext_of_singleton fun a => ?_
  have total : (Fintype.card α : ℝ≥0∞) * ν {a} = 1 := by
    rw [← measure_univ (μ := ν), ← Finset.coe_univ, ← sum_measure_singleton, Finset.sum_congr rfl fun b _ => h b a]
    simp
  rw [uniformOn_univ, Measure.count_singleton, one_div]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rwa [mul_comm] at total)

end QL
