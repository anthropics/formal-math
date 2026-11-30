/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Measure
public import QL.Analysis.Measure.Euclidean
import QL.Analysis.Asymp.Tactic.Rules
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import QL.Num.Logs.Basic
import QL.Num.Special.Stirling
import QL.LinAlg.Euclid.Norm

/-! # Volumes of balls -/

public section

namespace QL

open MeasureTheory Metric Module Real Filter Topology

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {d : ℕ} {r : ℝ}

theorem volume_real_closedBall (x : E) (hr : 0 ≤ r) :
    volume.real (closedBall x r) = r ^ finrank ℝ E * ballVol (finrank ℝ E) := by
  let e := (stdOrthonormalBasis ℝ E).repr
  rw [Measure.addHaar_real_closedBall' _ _ hr, ballVol, ← e.measurePreserving.measureReal_preimage
    measurableSet_closedBall.nullMeasurableSet, e.preimage_closedBall, map_zero]

theorem volume_real_ball (x : E) (hr : 0 < r) : volume.real (ball x r) = r ^ finrank ℝ E * ballVol (finrank ℝ E) := by
  rw [← volume_real_closedBall x hr.le, measureReal_ball _ x hr, Measure.addHaar_real_closedBall _ _ hr.le]

/-- `ω₀ = 1`. -/
theorem ballVol_zero : ballVol 0 = 1 := by
  simp [ballVol, Subsingleton.eq_univ_of_nonempty (nonempty_closedBall.2 zero_le_one), volume_euclideanSpace_eq_dirac]

theorem ballVol_eq (d : ℕ) : ballVol d = √π ^ d / Gamma (d / 2 + 1) := by
  rcases d.eq_zero_or_pos with rfl | hd
  · simp [ballVol_zero]
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [ballVol, Measure.real, EuclideanSpace.volume_closedBall]
    simpa using ENNReal.toReal_ofReal (by positivity)

@[sign] theorem ballVol_pos (d : ℕ) : 0 < ballVol d := by
  rw [ballVol_eq]
  positivity

private theorem volume_real_cube (hr : 0 ≤ r) :
    volume.real (WithLp.ofLp ⁻¹' closedBall 0 r : Set (EuclideanSpace ℝ (Fin d))) = (2 * r) ^ d := by
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measureReal_preimage measurableSet_closedBall.nullMeasurableSet]
  simp [measureReal_def, Real.volume_pi_closedBall, hr]

/-- The ball of radius `√d / 2` contains a unit cube. -/
theorem one_le_pow_mul_ballVol (d : ℕ) : 1 ≤ (√d / 2) ^ d * ballVol d := by
  have subset : WithLp.ofLp ⁻¹' closedBall 0 (1 / 2) ⊆ closedBall (0 : EuclideanSpace ℝ (Fin d)) (√d / 2) :=
    fun x hx => mem_closedBall_zero_iff.2 ((PiLp.norm_le_sqrt_card_mul (by norm_num) fun i =>
      (norm_le_pi_norm x.ofLp i).trans (mem_closedBall_zero_iff.1 hx)).trans_eq (by simp [div_eq_mul_inv]))
  simpa [volume_real_cube, volume_real_closedBall _ (show 0 ≤ √d / 2 by positivity)] using
    measureReal_mono (μ := volume) subset measure_closedBall_lt_top.ne

/-! ## Stirling's formula -/

theorem ballVol_mul_sqrt_le (hd : 1 ≤ d) : ballVol d * √(π * d) ≤ √(2 * π * exp 1 / d) ^ d := by
  logs [ballVol_eq d, le_Gamma_half d, Gamma_pos_of_pos (show (0 : ℝ) < d / 2 + 1 by positivity)]

theorem ballVol_le (hd : 1 ≤ d) : ballVol d ≤ (2 * π * exp 1 / d) ^ (d / 2 : ℝ) := by logs [ballVol_mul_sqrt_le hd]

end QL
