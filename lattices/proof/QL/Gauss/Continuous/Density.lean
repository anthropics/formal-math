/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Basic
import QL.Prob.Measure.Density

/-! # The density of the continuous Gaussian -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Module Real Common
open scoped InnerProductSpace ENNReal

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] {s : ℝ}

private theorem rpow_aux (hs : 0 < s) (n : ℕ) : (π / (π / s ^ 2)) ^ (n / 2 : ℝ) = s ^ n := by
  rw [div_div_cancel₀ pi_ne_zero, ← rpow_natCast s 2, ← rpow_mul hs.le, ← rpow_natCast]
  congr 1
  push_cast
  ring

theorem integral_gaussianWeight (hs : 0 < s) : ∫ x : F, gaussianWeight s x = s ^ finrank ℝ F := by
  rw [← rpow_aux hs, ← GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
  simp only [gaussianWeight]
  congr! 3
  ring

theorem integrable_gaussianWeight (hs : 0 < s) : Integrable (gaussianWeight s : F → ℝ) :=
  .of_integral_ne_zero (by rw [integral_gaussianWeight hs]; positivity)

omit [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] in
theorem gaussianDensity_nonneg (hs : 0 < s) (x : F) : 0 ≤ gaussianWeight s x / s ^ finrank ℝ F :=
  (div_pos (gaussianWeight_pos s x) (pow_pos hs _)).le

/-- GUARD. The density of `γ_s`. -/
theorem gaussMeasure_eq_withDensity (hs : 0 < s) :
    gaussianMeasure F s = volume.withDensity fun x => .ofReal (gaussianWeight s x / s ^ finrank ℝ F) := by
  have := isFiniteMeasure_withDensity_ofReal ((integrable_gaussianWeight (F := F) hs).div_const (s ^ finrank ℝ F)).2
  refine Measure.ext_of_charFun (funext fun y => ?_)
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (b := (π / s ^ 2 : ℝ))
    (by rw [Complex.ofReal_re]; positivity) Complex.I y
  have e : ((π : ℂ) / (π / s ^ 2 : ℝ)) ^ (finrank ℝ F / 2 : ℂ) = (s : ℂ) ^ finrank ℝ F := by
    rw [← Complex.ofReal_pow, ← rpow_aux hs (finrank ℝ F), Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have s_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have pi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
  rw [e, ← inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ s_ne), ← integral_const_mul] at h
  rw [charFun_gaussianMeasure, charFun_apply, integral_withDensity_ofReal (by fun_prop) (gaussianDensity_nonneg hs)]
  convert h.symm using 2
  · push_cast
    rw [Complex.I_sq]
    congr 1
    field
  · funext x
    rw [Complex.real_smul, gaussianWeight, Complex.exp_add, real_inner_comm]
    push_cast
    ring_nf

theorem gaussianMeasure_eq_withDensity_inv (hs : 0 < s) :
    gaussianMeasure F s = volume.withDensity fun x => .ofReal (s⁻¹ ^ finrank ℝ F * gaussianWeight s x) := by
  simp only [gaussMeasure_eq_withDensity hs, inv_pow, inv_mul_eq_div]

theorem realGaussian_eq_withDensity (hs : 0 < s) :
    realGaussian s = volume.withDensity fun x => .ofReal (gaussianWeight s x / s) := by
  simpa using gaussMeasure_eq_withDensity (F := ℝ) hs

theorem gaussianMeasure_apply (hs : 0 < s) {B : Set F} (hB : MeasurableSet B) :
    gaussianMeasure F s B = ∫⁻ x in B, .ofReal (gaussianWeight s x / s ^ finrank ℝ F) := by
  rw [gaussMeasure_eq_withDensity hs, withDensity_apply _ hB]

theorem lintegral_gaussianMeasure (hs : 0 < s) (f : F → ℝ≥0∞) :
    ∫⁻ x, f x ∂gaussianMeasure F s = ∫⁻ x, .ofReal (gaussianWeight s x / s ^ finrank ℝ F) * f x := by
  rw [gaussMeasure_eq_withDensity hs, lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop) (by simp)]
  rfl

theorem integral_gaussianMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hs : 0 < s) (f : F → E) :
    ∫ x, f x ∂gaussianMeasure F s = ∫ x, (gaussianWeight s x / s ^ finrank ℝ F) • f x := by
  rw [gaussMeasure_eq_withDensity hs, integral_withDensity_ofReal (by fun_prop) (gaussianDensity_nonneg hs)]

/-- In a Gaussian average the point `y` moves into the density. -/
theorem integral_add_gaussianMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hs : 0 < s) (f : F → E)
    (y : F) :
    ∫ z, f (y + z) ∂gaussianMeasure F s = (s ^ finrank ℝ F)⁻¹ • ∫ u, gaussianWeight s (u + -y) • f u := by
  rw [integral_gaussianMeasure hs, ← integral_smul, ← integral_add_right_eq_self _ (-y)]
  simp [div_eq_inv_mul, mul_smul]

theorem integrable_gaussianMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hs : 0 < s) {f : F → E} :
    Integrable f (gaussianMeasure F s) ↔ Integrable fun x => (gaussianWeight s x / s ^ finrank ℝ F) • f x := by
  rw [gaussMeasure_eq_withDensity hs, integrable_withDensity_ofReal_iff (by fun_prop) (gaussianDensity_nonneg hs)]

theorem integral_gaussianMeasure_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : F → E) :
    ∫ x, f x ∂gaussianMeasure F 1 = ∫ x, Real.exp (-Real.pi * ‖x‖ ^ 2) • f x := by
  simp [integral_gaussianMeasure one_pos, gaussianWeight]

theorem gaussianMeasure_real_apply (hs : 0 < s) {B : Set F} (hB : MeasurableSet B) :
    (gaussianMeasure F s).real B = ∫ x in B, gaussianWeight s x / s ^ finrank ℝ F := by
  rw [gaussMeasure_eq_withDensity hs, measureReal_withDensity_ofReal (by fun_prop) (gaussianDensity_nonneg hs) hB]

theorem gaussianMeasure_absolutelyContinuous (hs : 0 < s) : gaussianMeasure F s ≪ volume :=
  gaussMeasure_eq_withDensity (F := F) hs ▸ withDensity_absolutelyContinuous _ _

/-- The density is at most `s^(-n)`. -/
theorem gaussianMeasure_le_volume (hs : 0 < s) (B : Set F) :
    gaussianMeasure F s B ≤ .ofReal (1 / s ^ finrank ℝ F) * volume B := by
  rw [gaussMeasure_eq_withDensity hs, withDensity_apply', ← setLIntegral_const]
  gcongr with x
  exact gaussianWeight_le_one s x

theorem realGaussian_le_volume (hs : 0 < s) (B : Set ℝ) : realGaussian s B ≤ .ofReal (1 / s) * volume B := by
  simpa using gaussianMeasure_le_volume hs B

/-- The translate by `y` has the density `ρ_s(x - y) / s^n`. -/
theorem gaussianMeasure_map_add (hs : 0 < s) (y : F) : (gaussianMeasure F s).map (y + ·) =
    volume.withDensity fun x => .ofReal (gaussianWeight s (x - y) / s ^ finrank ℝ F) := by
  rw [gaussMeasure_eq_withDensity hs, withDensity_map_add (by fun_prop)]
  simp only [neg_add_eq_sub]

/-- The density of the translate by `y` with respect to the Gaussian itself. -/
theorem gaussianMeasure_map_add_eq_tilt (hs : 0 < s) (y : F) : (gaussianMeasure F s).map (y + ·) =
    (gaussianMeasure F s).withDensity fun x => .ofReal (exp ((2 * π * ⟪x, y⟫_ℝ - π * ‖y‖ ^ 2) / s ^ 2)) := by
  rw [gaussianMeasure_map_add hs, gaussMeasure_eq_withDensity hs,
    withDensity_ofReal_withDensity_ofReal (by fun_prop) (gaussianDensity_nonneg hs) (by fun_prop)]
  congr with x
  rw [div_mul_eq_mul_div, gaussianWeight, gaussianWeight, ← exp_add, norm_sub_sq_real]
  ring_nf

/-- The measure of a translate of a symmetric set [CDLP13, Lemma 3.3]. -/
theorem gaussianWeight_mul_gaussianMeasure_le (hs : 0 < s) {S : Set F} (hS : MeasurableSet S)
    (symm : ∀ x, -x ∈ S ↔ x ∈ S) (y : F) :
    .ofReal (gaussianWeight s y) * gaussianMeasure F s S ≤
      ∫⁻ x in S, .ofReal (gaussianWeight s (y + x) / s ^ finrank ℝ F) := by
  have mirror : ∫⁻ x in S, .ofReal (gaussianWeight s (y - x) / s ^ finrank ℝ F) =
      ∫⁻ x in S, .ofReal (gaussianWeight s (y + x) / s ^ finrank ℝ F) := by
    rw [← lintegral_indicator hS, ← lintegral_indicator hS, ← lintegral_neg_eq_self]
    exact lintegral_congr fun x => by by_cases hx : x ∈ S <;> simp [hx, symm]
  rw [← ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top, two_mul (∫⁻ x in S, _)]
  nth_rewrite 1 [← mirror]
  rw [← lintegral_add_left (by fun_prop), gaussianMeasure_apply hs hS, ← lintegral_const_mul _ (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.ofReal_add (gaussianDensity_nonneg hs _) (gaussianDensity_nonneg hs _),
    ← ENNReal.ofReal_mul (gaussianWeight_pos ..).le,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul two_pos.le, ← add_div, ← mul_div_assoc, ← mul_div_assoc]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    ((two_mul_gaussianWeight_mul_gaussianWeight_le s y x).trans_eq (add_comm ..)) (by positivity))

end QL
