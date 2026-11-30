/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Module.FiniteDimension
public import QL.Tactic.Small

/-! # The counting measure -/

public section

namespace MeasureTheory

/-- Sums are integrals for the counting measure. -/
theorem tsum_eq_integral_count {ι E : Type*} [Countable ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (g : ι → E) : ∑' i, g i = ∫ i, g i ∂.count := by
  have := FiniteDimensional.complete ℝ E
  by_cases hg : Integrable g .count
  · simp [integral_countable hg]
  · rw [integral_undef hg, tsum_eq_zero_of_not_summable]
    rwa [← summable_norm_iff, ← integrable_count_iff]

theorem isAddHaarMeasure_count {A : Type*} [AddGroup A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A]
    [BorelSpace A] : (Measure.count : Measure A).IsAddHaarMeasure where
  lt_top_of_isCompact _ h := Measure.count_apply_lt_top.2 h.finite_of_discrete
  open_pos _ _ h := Measure.count_ne_zero h

end MeasureTheory
