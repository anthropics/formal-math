/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Line
import QL.Prob.Distance.Measure
import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import QL.Prob.Distance.Pinsker
import QL.Prob.Distance.Scheffe
import QL.Prob.Measure.Density
import QL.Analysis.Measure.Integrable
public import PaperDetails.Common.Mixtures

/-! # Continuous Gaussians depend continuously on center and width -/

public section

namespace QL

open MeasureTheory ProbabilityTheory InformationTheory Module Real Common
open scoped InnerProductSpace ENNReal

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] {s s' : ℝ}

/-! ## The center -/

theorem tv_gaussianMeasure_shift_le (hs : 0 < s) (c c' : F) :
    ((gaussianMeasure F s).map (c + ·)).totalVariation ((gaussianMeasure F s).map (c' + ·)) ≤ ‖c - c'‖ / s := by
  rcases eq_or_ne c c' with rfl | ne
  · simp
  have hv : 0 < ‖c - c'‖ := norm_pos_iff.2 (sub_ne_zero.2 ne)
  set m := (‖c‖ ^ 2 - ‖c'‖ ^ 2) / 2
  have hH : MeasurableSet {x : F | m ≤ ⟪c - c', x⟫_ℝ} := measurableSet_le (by fun_prop) (by fun_prop)
  have nearer (x : F) : ‖x - c‖ ^ 2 ≤ ‖x - c'‖ ^ 2 ↔ m ≤ ⟪c - c', x⟫_ℝ := by
    rw [norm_sub_sq_real, norm_sub_sq_real, inner_sub_left, real_inner_comm x, real_inner_comm x]
    constructor <;> intro <;> simp only [m] at * <;> linarith
  have mass (a : F) : ((gaussianMeasure F s).map (a + ·)).real {x | m ≤ ⟪c - c', x⟫_ℝ} =
      (realGaussian (s * ‖c - c'‖)).real (Set.Ici (m - ⟪c - c', a⟫_ℝ)) := by
    rw [← gaussianMeasure_map_inner, map_measureReal_apply (by fun_prop) hH,
      map_measureReal_apply (by fun_prop) measurableSet_Ici]
    congr 1
    ext x
    simp [inner_add_right, add_comm]
  have gap : ⟪c - c', c⟫_ℝ - ⟪c - c', c'⟫_ℝ = ‖c - c'‖ ^ 2 := by rw [← inner_sub_right, real_inner_self_eq_norm_sq]
  refine (Measure.tv_eq_of_densities (gaussianMeasure_map_add hs c) (gaussianMeasure_map_add hs c') hH (fun x hx => ?_)
    fun x hx => ?_).trans_le ?_
  · have := (nearer x).2 hx
    simp only [gaussianWeight, neg_mul]
    gcongr
  · have := (lt_iff_lt_of_le_iff_le (nearer x)).2 (not_le.1 hx)
    simp only [gaussianWeight, neg_mul]
    gcongr
  · rw [mass, mass, sub_le_iff_le_add, ← Set.Ico_union_Ici_eq_Ici (b := m - ⟪c - c', c'⟫_ℝ) (by nlinarith)]
    refine (measureReal_union_le ..).trans (add_le_add_left (ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((realGaussian_le_volume (by positivity) _).trans_eq ?_)) _)
    rw [volume_Ico, sub_sub_sub_cancel_left, gap, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field

theorem tv_realGaussian_shift_le (hs : 0 < s) (c c' : ℝ) :
    ((realGaussian s).map (c + ·)).totalVariation ((realGaussian s).map (c' + ·)) ≤ |c - c'| / s := by
  simpa using tv_gaussianMeasure_shift_le hs c c'

/-! ## The width -/

/-- The density of `ν_s'` is at least `s / s'` times that of `ν_s`. -/
theorem smul_realGaussian_le (hs : 0 < s) (le : s ≤ s') : (s / s').toNNReal • realGaussian s ≤ realGaussian s' := by
  have hs' := hs.trans_le le
  rw [realGaussian_eq_withDensity hs, realGaussian_eq_withDensity hs', ENNReal.smul_def, ← ENNReal.ofReal,
    smul_withDensity_ofReal (by positivity)]
  refine withDensity_ofReal_mono fun x => ?_
  rw [show s / s' * (gaussianWeight s x / s) = gaussianWeight s x / s' by field_simp]
  simp only [gaussianWeight, neg_mul]
  gcongr

theorem klDiv_gaussianMeasure (hs : 0 < s) (hs' : 0 < s') : klDiv (gaussianMeasure F s') (gaussianMeasure F s) =
    .ofReal (finrank ℝ F * (((s' / s) ^ 2 - 1 - log ((s' / s) ^ 2)) / 2)) := by
  have hi := (integrable_norm_pow (μ := gaussianMeasure F s') 2).const_mul (π * (1 / s ^ 2 - 1 / s' ^ 2))
  rw [klDiv_of_exp_density (g := fun x => π * (1 / s ^ 2 - 1 / s' ^ 2) * ‖x‖ ^ 2 - finrank ℝ F * log (s' / s))
    (by fun_prop) ?_ (hi.sub (integrable_const _)), integral_sub hi (integrable_const _), integral_const_mul,
    integral_norm_sq_gaussianMeasure, log_pow]
  · simp only [integral_const, probReal_univ, one_smul]
    congr 1
    push_cast
    field
  · rw [gaussMeasure_eq_withDensity hs, gaussMeasure_eq_withDensity hs',
      withDensity_ofReal_withDensity_ofReal (by fun_prop) (gaussianDensity_nonneg hs) (by fun_prop)]
    congr with x
    rw [exp_sub, exp_nat_mul, exp_log (by positivity), div_mul_div_comm, ← mul_pow, mul_div_cancel₀ _ hs.ne',
      gaussianWeight, gaussianWeight, ← exp_add]
    ring_nf

/-- The divergence of `D_σ'` from `D_σ` is `(b² - 1 - ln b²) / 2` for `b = σ'/σ`. -/
theorem klDiv_realGaussian (hs : 0 < s) (hs' : 0 < s') :
    klDiv (realGaussian s') (realGaussian s) = .ofReal (((s' / s) ^ 2 - 1 - log ((s' / s) ^ 2)) / 2) := by
  simpa using klDiv_gaussianMeasure (F := ℝ) hs hs'

/-- `(b² - 1 - ln b²) / 2 ≤ (b - 1)²`. -/
theorem sq_sub_log_le {b : ℝ} (hb : 1 ≤ b) : (b ^ 2 - 1 - log (b ^ 2)) / 2 ≤ (b - 1) ^ 2 := by
  have le_log : (b - 1) - (b - 1) ^ 2 / 2 ≤ log b :=
    calc _ ≤ 2 * (b - 1) / (b - 1 + 2) := by
          rw [le_div_iff₀ (by linarith)]
          nlinarith [pow_nonneg (sub_nonneg.2 hb) 3]
      _ ≤ log (1 + (b - 1)) := le_log_one_add_of_nonneg (sub_nonneg.2 hb)
      _ = log b := by rw [add_sub_cancel]
  rw [log_pow]
  push_cast
  linarith

theorem tv_gaussianMeasure_le (hs : 0 < s) (le : s ≤ s') :
    (gaussianMeasure F s).totalVariation (gaussianMeasure F s') ≤ √(finrank ℝ F) * (s' / s - 1) := by
  have hb : 1 ≤ s' / s := (one_le_div hs).2 le
  rw [Measure.tv_comm]
  refine tv_le_of_klDiv (klDiv_gaussianMeasure hs (hs.trans_le le)) (mul_nonneg (sqrt_nonneg _) (sub_nonneg.2 hb)) ?_
  rw [mul_pow, sq_sqrt (Nat.cast_nonneg _), mul_left_comm]
  gcongr
  linarith [sq_sub_log_le hb, sq_nonneg (s' / s - 1)]

/-- Pinsker's inequality in dimension one. -/
theorem tv_realGaussian_le (hs : 0 < s) (le : s ≤ s') :
    (realGaussian s).totalVariation (realGaussian s') ≤ s' / s - 1 := by
  simpa using tv_gaussianMeasure_le (F := ℝ) hs le

end QL
