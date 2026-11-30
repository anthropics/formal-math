/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import QL.Num.Logs.Basic
import QL.Prob.Measure.Bounded
import QL.Num.Extended

/-! # The Lebesgue measure of the points where rounding jumps -/

public section

namespace MeasureTheory

open scoped ENNReal

open Real in
/-- A small change of `t` seldom changes `⌊c + a t⌋`. -/
theorem volume_floor_ne_le {τ : ℝ → ℝ} {h R : ℝ} (hτ : ∀ t, |τ t - t| ≤ h) (h₁ : h ≤ 1) (hR : 0 ≤ R) (a c : ℝ) :
    volume ({t | ⌊c + a * t⌋ ≠ ⌊c + a * τ t⌋} ∩ Set.Icc (-R) R) ≤ .ofReal ((2 * |a| * (R + 1) + 1) * (2 * h)) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have a_pos := abs_pos.2 ha
  let S := Finset.Icc ⌈c - |a| * (R + 1)⌉ ⌊c + |a| * (R + 1)⌋
  have cover : {t | ⌊c + a * t⌋ ≠ ⌊c + a * τ t⌋} ∩ Set.Icc (-R) R ⊆ ⋃ k ∈ S, Metric.closedBall ((k - c) / a) h := by
    rintro t ⟨ne, ht⟩
    have moved : |c + a * τ t - (c + a * t)| ≤ |a| * h := by
      rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul]
      gcongr
      exact hτ t
    have bounded : |a * t| ≤ |a| * R := by
      rw [abs_mul]
      gcongr
      exact abs_le.2 ht
    obtain ⟨k, hk⟩ := exists_int_of_floor_ne moved ne.symm
    refine Set.mem_biUnion (x := k) ?_ ?_
    · have small := mul_le_mul_of_nonneg_left h₁ a_pos.le
      rw [abs_le] at hk bounded
      exact Finset.mem_Icc.2 ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
    · rwa [Metric.mem_closedBall', dist_eq, div_sub' ha, abs_div, div_le_iff₀' a_pos, sub_sub, abs_sub_comm]
  have few : (S.card : ℝ≥0∞) ≤ .ofReal (2 * |a| * (R + 1) + 1) :=
    Int.card_Icc .. ▸ ENNReal.toNat_le_ofReal (by positivity) (by logs)
  refine ((measure_mono cover).trans (measure_biUnion_finset_le ..)).trans ?_
  simp only [volume_closedBall, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * |a| * (R + 1) + 1)]
  exact mul_le_mul_left few _

end MeasureTheory
