/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Moments
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # The continuous Gaussian on the line: tails, the mean of the absolute value -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Module Real Common

variable {s t : ℝ}

/-- The two-sided tail without the factor `2`. -/
theorem realGaussian_abs_tail_sharp (hs : 0 < s) (ht : 0 ≤ t) :
    (realGaussian s).real {e | t * s ≤ |e|} ≤ exp (-π * t ^ 2) := by
  have := nullSingletonClass_realGaussian hs.ne'
  have half (a : ℝ) : (realGaussian s).real (Set.Ici a) = ∫ u in Set.Ici 0, gaussianWeight s (u + a) / s := by
    rw [← gaussianMeasure_real, gaussianMeasure_real_apply hs measurableSet_Ici,
      ← (measurePreserving_add_right volume a).setIntegral_preimage_emb (measurableEmbedding_addRight a)]
    simp
  have symm (a : ℝ) : (realGaussian s).real (Set.Iic (-a)) = (realGaussian s).real (Set.Ici a) := by
    rw [← Measure.map_neg_eq_self (realGaussian s), map_measureReal_apply measurable_neg measurableSet_Iic,
      Measure.map_neg_eq_self]
    simp
  have right_half : 2 * (realGaussian s).real (Set.Ici 0) = 1 := by
    have := measureReal_add_measureReal_compl (μ := realGaussian s) (measurableSet_Ici (a := 0))
    rw [Set.compl_Ici, measureReal_congr Iio_ae_eq_Iic, ← neg_zero, symm, neg_zero, probReal_univ] at this
    linarith
  have shift : (realGaussian s).real (Set.Ici (t * s)) ≤ exp (-π * t ^ 2) * (realGaussian s).real (Set.Ici 0) := by
    rw [half, half, ← integral_const_mul]
    refine setIntegral_mono_on (((integrable_gaussianWeight hs).comp_add_right _).div_const _).integrableOn
      ((((integrable_gaussianWeight hs).comp_add_right 0).div_const _).const_mul _).integrableOn measurableSet_Ici
        fun u hu => ?_
    rw [← mul_div_assoc, add_zero]
    gcongr
    rw [gaussianWeight, gaussianWeight, ← exp_add, ← mul_add, neg_mul, neg_mul, norm_eq_abs, norm_eq_abs,
      sq_abs, sq_abs, add_div' _ _ _ (by positivity)]
    gcongr
    nlinarith [mul_nonneg (Set.mem_Ici.1 hu) (mul_nonneg ht hs.le)]
  calc _ ≤ (realGaussian s).real (Set.Iic (-(t * s)) ∪ Set.Ici (t * s)) :=
        measureReal_mono fun x hx => (le_abs.1 hx).symm.imp_left le_neg.1
    _ ≤ 2 * (realGaussian s).real (Set.Ici (t * s)) := (measureReal_union_le ..).trans_eq (by rw [symm, two_mul])
    _ ≤ exp (-π * t ^ 2) * (2 * (realGaussian s).real (Set.Ici 0)) := by linarith
    _ = _ := by rw [right_half, mul_one]

theorem realGaussian_abs_tail (hs : 0 < s) (ht : 0 ≤ t) :
    (realGaussian s).real {e | t * s ≤ |e|} ≤ 2 * exp (-π * t ^ 2) :=
  (realGaussian_abs_tail_sharp hs ht).trans (le_mul_of_one_le_left (exp_pos _).le one_le_two)

private theorem integral_Ioi_mul_gaussianWeight (hs : 0 < s) (u : ℝ) :
    ∫ x in Set.Ioi u, x * gaussianWeight s x = s ^ 2 / (2 * π) * gaussianWeight s u := by
  have rate : 0 < π / s ^ 2 := by positivity
  have rho_eq (x : ℝ) : gaussianWeight s x = exp (-(π / s ^ 2) * x ^ 2) := by
    rw [gaussianWeight, norm_eq_abs, sq_abs]
    ring_nf
  have primitive (x : ℝ) : HasDerivAt (fun x => -(s ^ 2 / (2 * π)) * exp (-(π / s ^ 2) * x ^ 2))
      (x * exp (-(π / s ^ 2) * x ^ 2)) x := by
    convert (((hasDerivAt_pow 2 x).const_mul (-(π / s ^ 2))).exp.const_mul (-(s ^ 2 / (2 * π)))) using 1
    field_simp
    simp [mul_comm]
  have limit := (tendsto_exp_atBot.comp ((Filter.tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg
    (neg_neg_of_pos rate))).const_mul (-(s ^ 2 / (2 * π)))
  simp only [rho_eq]
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => primitive x) (integrable_mul_exp_neg_mul_sq rate).integrableOn
    limit]
  ring

theorem integral_abs_realGaussian (hs : 0 < s) : ∫ x, |x| ∂realGaussian s = s / π := by
  have even (x : ℝ) : (gaussianWeight s x / s) • |x| = (fun y => s⁻¹ * (y * gaussianWeight s y)) |x| := by
    simp only [gaussianWeight, norm_eq_abs, abs_abs, smul_eq_mul]
    ring
  rw [← gaussianMeasure_real, integral_gaussianMeasure hs]
  simp only [finrank_self, pow_one, even]
  rw [integral_comp_abs (f := fun y => s⁻¹ * (y * gaussianWeight s y)), integral_const_mul,
    integral_Ioi_mul_gaussianWeight hs, gaussianWeight_zero]
  field_simp

end QL
