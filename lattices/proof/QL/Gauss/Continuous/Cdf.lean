/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Laws
public import QL.Gauss.Continuous.Primitive
public import QL.Gauss.Continuous.Line
public import Mathlib.Probability.CDF
import QL.Gauss.Continuous.Std
import Mathlib.Analysis.Real.Pi.Bounds
import QL.Prob.Measure.Density
import QL.Prob.Measure.Interval

/-! # The distribution function of the Gaussian on the line -/

public section

open Real MeasureTheory Set Filter QL.Common

namespace QL

variable {s : ℝ}

open ProbabilityTheory in
theorem cdf_realGaussian (hs : 0 < s) (x : ℝ) : cdf (realGaussian s) x = 2⁻¹ + s⁻¹ * gaussPrimitive (π / s ^ 2) x := by
  have mass := integral_Iic_gauss (a := π / s ^ 2) (by positivity) x
  rw [div_div_cancel₀ pi_ne_zero, sqrt_sq hs.le] at mass
  rw [cdf_eq_real, realGaussian_eq_withDensity hs, measureReal_withDensity_ofReal (by fun_prop)
    (fun _ => (div_pos (gaussianWeight_pos ..) hs).le) measurableSet_Iic, integral_div]
  simp only [gaussianWeight, norm_eq_abs, sq_abs, show ∀ u : ℝ, -π * (u ^ 2 / s ^ 2) = -(π / s ^ 2) * u ^ 2 by
    intro; ring, mass]
  field

/-! ## Width `1` -/

namespace Draw

variable {a x : ℝ}

theorem cdf_eq_cdf : cdf = ProbabilityTheory.cdf (gaussianMeasure ℝ 1) :=
  funext fun _ => (ProbabilityTheory.cdf_eq_real ..).symm

theorem cdf_eq (x : ℝ) : cdf x = 2⁻¹ + gaussPrimitive π x := by simp [cdf_eq_cdf, cdf_realGaussian one_pos]

theorem abs_cdf_sub_le (x y : ℝ) : |cdf x - cdf y| ≤ |x - y| := by
  rw [cdf_eq, cdf_eq, add_sub_add_left_eq_sub]
  exact abs_gaussPrimitive_sub_le pi_pos.le x y

theorem strictMono_cdf : StrictMono cdf := fun x y h => by rw [cdf_eq, cdf_eq]; linarith [strictMono_gaussPrimitive π h]

theorem continuous_cdf : Continuous cdf := by
  rw [funext cdf_eq]
  exact continuous_const.add (continuous_gaussPrimitive π)

theorem cdf_nonneg (x : ℝ) : 0 ≤ cdf x := measureReal_nonneg

theorem cdf_lt_one (x : ℝ) : cdf x < 1 := (strictMono_cdf (lt_add_one x)).trans_le measureReal_le_one

theorem cdf_neg (x : ℝ) : cdf (-x) = 1 - cdf x := by rw [cdf_eq, cdf_eq, gaussPrimitive_neg]; ring

theorem one_sub_cdf_le (hx : 2 ≤ x) : 1 - cdf x ≤ exp (-x) := by
  refine le_of_tendsto ((cdf_eq_cdf ▸ ProbabilityTheory.tendsto_cdf_atTop (gaussianMeasure ℝ 1)).sub_const (cdf x)) ?_
  filter_upwards [eventually_ge_atTop x] with y hy
  rw [cdf_eq, cdf_eq]
  linarith [gaussPrimitive_sub_le (a := π) (by linarith [pi_gt_three]) hx hy]

/-- The value of the distribution function at a sample is uniform. -/
theorem measurePreserving_cdf : MeasurePreserving cdf (gaussianMeasure ℝ 1) (volume.restrict (Ico 0 1)) :=
  cdf_eq_cdf ▸ ProbabilityTheory.measurePreserving_cdf (cdf_eq_cdf ▸ continuous_cdf) (cdf_eq_cdf ▸ strictMono_cdf)

theorem real_cdf_mem_le {b : ℝ} (h : a ≤ b) : (gaussianMeasure ℝ 1).real {x | cdf x ∈ Ico a b} ≤ b - a :=
  (measurePreserving_cdf.measureReal_preimage measurableSet_Ico.nullMeasurableSet).trans_le
    ((ENNReal.toReal_mono measure_Ico_lt_top.ne (Measure.restrict_le_self _)).trans_eq (volume_real_Ico_of_le h))

end Draw

/-! ## The standard Gaussian -/

open ProbabilityTheory

theorem cdf_gaussianReal_eq_cdf (x : ℝ) : cdf (gaussianReal 0 1) x = Draw.cdf (x * (√(2 * π))⁻¹) := by
  rw [cdf_eq_real, ← realGaussian_sqrt_two_pi, ← mul_one √_, ← realGaussian_map_const_mul,
    map_measureReal_apply (by fun_prop) measurableSet_Iic, preimage_const_mul_Iic₀ _ (by positivity), mul_one, Draw.cdf,
    gaussianMeasure_real, div_eq_mul_inv]

end QL
