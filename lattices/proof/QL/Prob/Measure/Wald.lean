/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import QL.Tactic.Small

/-! # Bounds for expectations on what is known; Wald's inequality -/

public section

open scoped ENNReal
open MeasureTheory

namespace QL.Counting

variable {γ Ω : Type} [m : MeasurableSpace Ω] {μ : Measure Ω}

/-- A bound for the expectation conditionally on a random element `Φ` with countably many values. -/
theorem lintegral_le_of_fibers {Φ : Ω → γ} (hc : (Set.range Φ).Countable) (hm : ∀ c, MeasurableSet {ω | Φ ω = c})
    {x : Ω → ℝ≥0∞} {T : ℝ≥0∞} (hT : ∀ c ∈ Set.range Φ, ∫⁻ ω in {ω | Φ ω = c}, x ω ∂μ ≤ T * μ {ω | Φ ω = c}) {B}
    (hB : MeasurableSet[.comap Φ ⊤] B) : ∫⁻ ω in B, x ω ∂μ ≤ T * μ B := by
  obtain ⟨C, -, rfl⟩ := hB
  have := (hc.mono (Set.inter_subset_right (s := C))).to_subtype
  have e : Φ ⁻¹' C = ⋃ c : ↥(C ∩ Set.range Φ), {ω | Φ ω = c} := by ext ω; simp
  have d : Pairwise (Function.onFun Disjoint fun c : ↥(C ∩ Set.range Φ) => {ω | Φ ω = c}) := fun _ _ hne =>
    Set.disjoint_left.2 fun ω a b => hne (Subtype.ext (a.symm.trans b))
  rw [e, lintegral_iUnion (fun _ => hm _) d, measure_iUnion d fun _ => hm _, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun c => hT c c.2.2

/-- PAPER. P01 (Wald), after Definition 9.7. The `i`-th call is made on the event `A i`, which the history `ℱ i`
determines. -/
theorem wald (ℱ : ℕ → MeasurableSpace Ω) (hℱ : ∀ i, ℱ i ≤ m)
    {x : ℕ → Ω → ℝ≥0∞} (hx : ∀ i, Measurable (x i)) {A : ℕ → Set Ω} (hA : ∀ i, MeasurableSet[ℱ i] (A i))
    (h0 : ∀ i, ∀ ω ∉ A i, x i ω = 0) {T : ℝ≥0∞} (hT : ∀ i B, MeasurableSet[ℱ i] B → ∫⁻ ω in B, x i ω ∂μ ≤ T * μ B) :
    ∫⁻ ω, ∑' i, x i ω ∂μ ≤ T * ∫⁻ ω, ∑' i, (A i).indicator 1 ω ∂μ := by
  have hA' (i) := hℱ i _ (hA i)
  rw [lintegral_tsum fun i => (hx i).aemeasurable,
    lintegral_tsum fun i => (measurable_one.indicator (hA' i)).aemeasurable, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [lintegral_indicator_one (hA' i), ← Set.indicator_eq_self.2 (Function.support_subset_iff'.2 (h0 i)),
    lintegral_indicator (hA' i)]
  exact hT i _ (hA i)

end QL.Counting
