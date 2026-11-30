/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Data.Nat.Count
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # Executions that are stopped when the steps of some kind exceed a number -/

public section

open scoped ENNReal

namespace QL

open MeasureTheory Classical ENNReal in
/-- PAPER. Proof of P01 Corollary 9.9, the stop and «More generally», for any choice of the steps that are counted. The
execution `ω` has `len ω` steps, numbered from `0`, and is stopped as soon as more than `2 T` are counted. If at most
`T` are counted on average, it is stopped with probability at most `1/2`. If the monotone `p` bounds the number of the
other steps of each initial segment in terms of the counted ones, few steps are made. -/
theorem anyCount :
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (len : Ω → ℕ∞) (counted : Ω → ℕ → Prop) (T : ℕ) (p : ℕ → ℕ),
      let total ω : ℝ≥0∞ := {i : ℕ | i < len ω ∧ counted ω i}.encard
      (AEMeasurable total μ → ∫⁻ ω, total ω ∂μ ≤ T →
        μ {ω | ∃ i : ℕ, i ≤ len ω ∧ 2 * T < Nat.count (counted ω) i} ≤ 1 / 2) ∧
      (Monotone p → (∀ ω (i : ℕ), i ≤ len ω → Nat.count (¬counted ω ·) i ≤ p (Nat.count (counted ω) i)) →
        ∀ ω (i : ℕ), i ≤ len ω → (∀ j < i, Nat.count (counted ω) j ≤ 2 * T) → i ≤ 2 * T + 1 + p (2 * T + 1)) := by
  intro Ω _ μ len counted T p total
  refine ⟨fun measurable mean => ?_, fun mono others ω i begun running => ?_⟩
  · have many : {ω | ∃ i : ℕ, i ≤ len ω ∧ 2 * T < Nat.count (counted ω) i} ⊆ {ω | (2 * T + 1 : ℕ) ≤ total ω} := by
      rintro ω ⟨i, begun, exceeded⟩
      have part : ↑((Finset.range i).filter (counted ω)) ⊆ {i : ℕ | i < len ω ∧ counted ω i} := fun j hj =>
        have ⟨early, hj⟩ := Finset.mem_filter.1 hj
        ⟨(Nat.cast_lt.2 (Finset.mem_range.1 early)).trans_le begun, hj⟩
      have count := Set.encard_le_encard part
      rw [Set.encard_coe_eq_coe_finsetCard, ← Nat.count_eq_card_filter_range] at count
      exact ENat.toENNReal_le.2 ((Nat.cast_le.2 exceeded).trans count)
    have markov := (mul_meas_ge_le_lintegral₀ measurable (2 * T + 1 : ℕ)).trans mean
    refine (measure_mono many).trans ((ENNReal.mul_le_mul_iff_right (a := (2 * T + 1 : ℕ)) (by simp)
      (ENNReal.natCast_ne_top _)).1 (markov.trans ?_))
    rw [mul_one_div, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    exact_mod_cast (by omega : T * 2 ≤ 2 * T + 1)
  · have few : Nat.count (counted ω) i ≤ 2 * T + 1 := by
      obtain _ | i := i
      · simp
      · have := running i i.lt_succ_self
        rw [Nat.count_succ]
        split_ifs <;> omega
    have all : Nat.count (counted ω) i + Nat.count (¬counted ω ·) i = i := by
      simp only [Nat.count_eq_card_filter_range, Finset.card_filter_add_card_filter_not, Finset.card_range]
    have := (others ω i begun).trans (mono few)
    omega

end QL
