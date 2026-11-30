/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Measure.BallVolume
public import QL.Lattice.Haar.Scale
import QL.Lattice.Haar.Siegel
import QL.Lattice.Euclid.Flag.Basic

/-! # Short vectors of a random lattice, by Siegel's mean value theorem -/

public section

namespace QL.Haar

open MeasureTheory Module Euclid
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : ∀ k, Measure (LatticeSpace k)} {W : Submodule ℝ E} {v : ℝ}

/-- PAPER. P02 Section 13.3: the measures `μ_k` exist. -/
theorem exists_family : ∃ μ, Family μ :=
  ⟨fun k => (exists_isHaarRandom k).choose, fun k _ => (exists_isHaarRandom k).choose_spec⟩

/-- Siegel's mean value theorem for `μ_(W,v)`. -/
theorem mean_tsum (hμ : Family μ) (hW : 2 ≤ finrank ℝ W) (hv : 0 < v) {f : E → ℝ≥0∞} (hf : Measurable f) :
    mean μ W v (fun M => ∑' y : {y // y ∈ M ∧ y ≠ 0}, f y) = ENNReal.ofReal v⁻¹ * ∫⁻ y : W, f y := by
  set L := v ^ (finrank ℝ W : ℝ)⁻¹ • (frame W).toLinearMap with hL
  have hi : Function.Injective L := LinearMap.ker_eq_bot.1 (ker_smul_isometry _ (by positivity))
  rw [← lintegral_frame (by omega) hv,
    ← Haar.siegelMean _ hW _ (hμ _ (by omega)) _ (hf.fun_comp L.continuous_of_finiteDimensional.measurable)]
  refine lintegral_congr fun x => (tsum_congr_set_coe f (s := {y | y ∈ place _ v x ∧ y ≠ 0}) ?_).trans
    (tsum_image f (s := {u | u ∈ lattice x ∧ u ≠ 0}) hi.injOn)
  ext y
  exact ⟨fun ⟨⟨u, hu, e⟩, h0⟩ => ⟨u, ⟨hu, fun h => h0 (by rw [← e, h, map_zero])⟩, e⟩,
    fun ⟨u, hu, e⟩ => ⟨⟨u, hu.1, e⟩, e ▸ (map_ne_zero_iff _ hi).2 hu.2⟩⟩

/-- The expected number of nonzero points of norm below `t`, by Siegel's mean value theorem. -/
theorem mean_count_short (hμ : Family μ) (hW : 2 ≤ finrank ℝ W) (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    mean μ W v (fun M => ∑' y : {y // y ∈ M ∧ y ≠ 0}, (Metric.ball (0 : E) t).indicator 1 y.1) =
      .ofReal (ballVol (finrank ℝ W) * t ^ finrank ℝ W / v) := by
  have ball : ∫⁻ y : W, (Metric.ball (0 : E) t).indicator 1 y.1 =
      .ofReal (t ^ finrank ℝ W * ballVol (finrank ℝ W)) := by
    rw [← volume_real_ball (0 : W) ht, ofReal_measureReal measure_ball_lt_top.ne,
      ← lintegral_indicator_one measurableSet_ball]
    exact lintegral_congr fun y => by simp [Set.indicator]
  rw [mean_tsum hμ hW hv (measurable_one.indicator measurableSet_ball), ball, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- By Siegel's mean value theorem, the expected number of nonzero points of norm below `t` is at most
`(2πe/k)^(k/2) t^k/v`. -/
theorem mean_count_short_le (hμ : Family μ) (hW : 2 ≤ finrank ℝ W) (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    mean μ W v (fun M => ∑' y : {y // y ∈ M ∧ y ≠ 0}, (Metric.ball (0 : E) t).indicator 1 y.1) ≤
      .ofReal ((2 * Real.pi * Real.exp 1 / finrank ℝ W) ^ (finrank ℝ W / 2 : ℝ) * t ^ finrank ℝ W / v) := by
  grw [mean_count_short hμ hW hv ht, ballVol_le (by omega)]

omit [MeasurableSpace E] [BorelSpace E] in
open Classical in
/-- The short points come in pairs `±x`. -/
theorem mean_short_le_half (hW : 1 ≤ finrank ℝ W) (hv : 0 < v) (t : ℝ) :
    mean μ W v (fun M => if successiveMinimum M 1 < t then 1 else 0) ≤ .ofReal (1 / 2) *
      mean μ W v fun M => ∑' y : {y // y ∈ M ∧ y ≠ 0}, (Metric.ball (0 : E) t).indicator 1 y.1 := by
  rw [show ENNReal.ofReal (1 / 2) = 2⁻¹ by simp [ENNReal.ofReal_inv_of_pos]]
  refine le_of_le_of_eq ?_ (lintegral_const_mul' 2⁻¹ _ (by simp))
  refine mean_mono (G := fun M => 2⁻¹ * ∑' y : {y // y ∈ M ∧ y ≠ 0}, (Metric.ball (0 : E) t).indicator 1 y.1) hv hW
    fun M lat hM _ => ?_
  split_ifs with h
  · obtain ⟨y, hy, h0, shortest⟩ := exists_shortest lat
      (lat.one_le_rk_iff.1 (by rwa [lat.rk_eq_finrank_linearSpan, hM]))
    have short := shortest.trans_lt h
    have distinct : (⟨y, hy, h0⟩ : {y // y ∈ M ∧ y ≠ 0}) ≠ ⟨-y, neg_mem hy, neg_ne_zero.2 h0⟩ := fun e =>
      h0 ((smul_eq_zero_iff_right (two_ne_zero' ℝ)).1
        ((two_smul ℝ y).trans (add_eq_zero_iff_eq_neg.2 (congrArg Subtype.val e))))
    refine le_of_eq_of_le ?_
      (mul_le_mul_right (ENNReal.sum_le_tsum {⟨y, hy, h0⟩, ⟨-y, neg_mem hy, neg_ne_zero.2 h0⟩}) _)
    rw [Finset.sum_pair distinct]
    simp [Set.indicator, short, one_add_one_eq_two, ENNReal.inv_mul_cancel]
  · exact zero_le

open Classical in
/-- The probability that the first minimum is below `t`, by the volume of the ball. -/
theorem mean_short_le (hμ : Family μ) (hW : 2 ≤ finrank ℝ W) (hv : 0 < v) {t : ℝ} (ht : 0 < t) :
    mean μ W v (fun M => if successiveMinimum M 1 < t then 1 else 0) ≤
      .ofReal (1 / 2 * ballVol (finrank ℝ W) * t ^ finrank ℝ W / v) := by
  refine (mean_short_le_half (by omega) hv t).trans_eq ?_
  rw [mean_count_short hμ hW hv ht, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end QL.Haar
