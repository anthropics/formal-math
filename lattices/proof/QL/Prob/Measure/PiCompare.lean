/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import QL.Tactic.Small
import QL.Prob.Measure.Pi

/-! # Product measures are compared one coordinate after the other -/

public section

open scoped ENNReal

namespace MeasureTheory

variable {ι X : Type*} [MeasurableSpace X]

theorem pi_le_smul [Fintype ι] {μ ν : ι → Measure X} [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)] {c : ℝ≥0∞}
    (h : ∀ i, μ i ≤ c • ν i) : Measure.pi μ ≤ c ^ Fintype.card ι • Measure.pi ν := by
  classical
  refine Measure.le_iff.2 fun B hB => ?_
  rcases B.eq_empty_or_nonempty with rfl | ⟨x, -⟩
  · simp
  have meas := measurable_one.indicator (β := ℝ≥0∞) hB
  have partial_ (s : Finset ι) (y) :
      lmarginal μ s (B.indicator 1) y ≤ c ^ s.card * lmarginal ν s (B.indicator 1) y := by
    induction s using Finset.induction generalizing y with
    | empty => simp
    | insert i s hi ih =>
      rw [lmarginal_insert _ meas hi, lmarginal_insert _ meas hi, Finset.card_insert_of_notMem hi, pow_succ', mul_assoc,
        ← lintegral_const_mul _ ((meas.lmarginal ν).fun_comp (measurable_update y)), ← smul_eq_mul,
        ← lintegral_smul_measure]
      exact lintegral_mono' (h i) fun t => ih _
  simpa [lmarginal_univ, hB] using partial_ .univ x

/-- The coordinate `i` is integrated last, against another measure than the others. -/
private theorem lintegral_lmarginal_swap [DecidableEq ι] {ν : ι → Measure X} [∀ i, IsProbabilityMeasure (ν i)]
    (μ : Measure X) [IsProbabilityMeasure μ] {f : (ι → X) → ℝ≥0∞} (hf : Measurable f) {s : Finset ι} {i : ι}
    (hi : i ∉ s) (y : ι → X) : ∫⁻ t, lmarginal ν s f (Function.update y i t) ∂μ =
      lmarginal ν s (fun x => ∫⁻ t, f (Function.update x i t) ∂μ) y := by
  have unchanged (g) : lmarginal (Function.update ν i μ) s g = lmarginal ν s g := by
    unfold lmarginal
    rw [funext fun j : s => Function.update_of_ne (ne_of_mem_of_not_mem j.2 hi) μ ν]
  have swap := congrFun (lmarginal_insert' (μ := Function.update ν i μ) f hf hi) y
  rwa [lmarginal_insert f hf hi, unchanged, unchanged, Function.update_self] at swap

/-- The coordinates are exchanged one after the other. -/
theorem lintegral_pi_le_add [Fintype ι] [DecidableEq ι] {μ ν : ι → Measure X} [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {f : (ι → X) → ℝ≥0∞} (hf : Measurable f) {ε : ℝ≥0∞}
    (h : ∀ i y, ∫⁻ t, f (Function.update y i t) ∂μ i ≤ ∫⁻ t, f (Function.update y i t) ∂ν i + ε) :
    ∫⁻ x, f x ∂.pi μ ≤ ∫⁻ x, f x ∂.pi ν + Fintype.card ι * ε := by
  rcases isEmpty_or_nonempty (ι → X) with e | ⟨⟨x⟩⟩
  · simp
  have partial_ (s : Finset ι) (y) : lmarginal μ s f y ≤ lmarginal ν s f y + s.card * ε := by
    induction s using Finset.induction generalizing y with
    | empty => simp
    | insert i s hi ih =>
      rw [lmarginal_insert f hf hi, lmarginal_insert' f hf hi, Finset.card_insert_of_notMem hi, Nat.cast_add_one,
        add_one_mul]
      refine (lintegral_mono fun t => ih _).trans ?_
      rw [lintegral_add_right _ measurable_const, lintegral_lmarginal_swap (μ i) hf hi, lintegral_const, measure_univ,
        mul_one, add_comm _ ε, ← add_assoc]
      refine add_le_add_left ((lintegral_mono fun _ => h i _).trans_eq ?_) _
      rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      rfl
  simpa only [lmarginal_univ, Finset.card_univ] using partial_ .univ x

end MeasureTheory
