/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import QL.Gauss.Continuous.Density
import Mathlib.Probability.Distributions.Gaussian.Fernique
import QL.Analysis.Measure.Integrable

/-! # Moments, Laplace and Fourier transforms of the continuous Gaussian -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Module Real Common
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] {s : ℝ}

/-- Functions of mild growth are integrable, by Fernique's theorem. -/
theorem Mild.integrable {μ : Measure F} [IsGaussian μ] {E : Type*} [NormedAddCommGroup E] {f : F → E} (hf : Mild f)
    (meas : AEStronglyMeasurable f μ) : Integrable f μ := by
  obtain ⟨δ, hδ, int⟩ := IsGaussian.exists_integrable_exp_sq μ
  obtain ⟨C, hC⟩ := hf δ hδ
  exact (int.const_mul C).mono' meas (.of_forall hC)

theorem integrable_norm_pow {μ : Measure F} [IsGaussian μ] (k : ℕ) : Integrable (fun y : F => ‖y‖ ^ k) μ :=
  Mild.integrable (by fun_prop) (by fun_prop)

theorem integral_sq_gaussianReal (v : NNReal) : ∫ x, x ^ 2 ∂gaussianReal 0 v = v := by
  simpa [variance_eq_integral measurable_id'.aemeasurable] using variance_fun_id_gaussianReal (μ := 0) (v := v)

theorem integral_sq_realGaussian (s : ℝ) : ∫ x, x ^ 2 ∂realGaussian s = s ^ 2 / (2 * π) :=
  (integral_sq_gaussianReal _).trans (coe_toNNReal _ (by positivity))

theorem integrable_inner_sq {μ : Measure F} [IsGaussian μ] (a : F) : Integrable (fun x => ⟪a, x⟫_ℝ ^ 2) μ :=
  Mild.integrable (by fun_prop) (by fun_prop)

theorem integral_inner_sq_gaussianMeasure (s : ℝ) (a : F) :
    ∫ x, ⟪a, x⟫_ℝ ^ 2 ∂gaussianMeasure F s = s ^ 2 * ‖a‖ ^ 2 / (2 * π) := by
  rw [← mul_pow, ← integral_sq_realGaussian, ← gaussianMeasure_map_inner, integral_map (by fun_prop) (by fun_prop)]

theorem integral_norm_sq_gaussianMeasure (s : ℝ) :
    ∫ x, ‖x‖ ^ 2 ∂gaussianMeasure F s = finrank ℝ F * s ^ 2 / (2 * π) := by
  simp only [← (stdOrthonormalBasis ℝ F).sum_sq_inner_right]
  simp [integral_finsetSum _ fun i _ => integrable_inner_sq _, integral_inner_sq_gaussianMeasure, mul_div_assoc]

theorem integrable_exp_inner {μ : Measure F} [IsGaussian μ] (c : ℝ) (y : F) :
    Integrable (fun x => exp (c * ⟪y, x⟫_ℝ)) μ :=
  Mild.integrable (by simpa only [inner_smul_right, real_inner_comm y] using! Mild.exp_inner (c • y)) (by fun_prop)

theorem integral_exp_inner_gaussianMeasure (s c : ℝ) (y : F) :
    ∫ x, exp (c * ⟪y, x⟫_ℝ) ∂gaussianMeasure F s = exp (s ^ 2 * ‖y‖ ^ 2 * c ^ 2 / (4 * π)) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := ((s * ‖y‖) ^ 2 / (2 * π)).toNNReal)) c
  rw [mgf, ← realGaussian, ← gaussianMeasure_map_inner, integral_map (by fun_prop) (by fun_prop),
    coe_toNNReal _ (by positivity)] at h
  rw [h]
  ring_nf

theorem lintegral_exp_inner_gaussianMeasure (s : ℝ) (y : F) :
    ∫⁻ x, .ofReal (exp (2 * π * ⟪y, x⟫_ℝ)) ∂gaussianMeasure F s = .ofReal (exp (π * s ^ 2 * ‖y‖ ^ 2)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_inner ..) (.of_forall fun _ => (exp_pos _).le),
    integral_exp_inner_gaussianMeasure]
  congr 2
  field

theorem integral_exp_norm_sq_gaussianMeasure (hs : 0 < s) {a : ℝ} (ha : a * s ^ 2 < π) :
    Integrable (fun y : F => exp (a * ‖y‖ ^ 2)) (gaussianMeasure F s) ∧
      ∫ y, exp (a * ‖y‖ ^ 2) ∂gaussianMeasure F s = (√(1 - a * s ^ 2 / π))⁻¹ ^ finrank ℝ F := by
  have gap : 0 < 1 - a * s ^ 2 / π := sub_pos.2 ((div_lt_one pi_pos).2 ha)
  have width_pos : 0 < s / √(1 - a * s ^ 2 / π) := by positivity
  have e (y : F) : (gaussianWeight s y / s ^ finrank ℝ F) • exp (a * ‖y‖ ^ 2) =
      gaussianWeight (s / √(1 - a * s ^ 2 / π)) y / s ^ finrank ℝ F := by
    rw [smul_eq_mul, div_mul_eq_mul_div, gaussianWeight, gaussianWeight, ← exp_add, div_pow, sq_sqrt gap.le]
    congr 2
    field
  simp only [integrable_gaussianMeasure_iff hs, integral_gaussianMeasure hs, e]
  refine ⟨(integrable_gaussianWeight width_pos).div_const _, ?_⟩
  rw [integral_div, integral_gaussianWeight width_pos, ← div_pow]
  congr 1
  field

theorem integrable_of_lipschitz {μ : Measure F} [IsGaussian μ] {E : Type*} [NormedAddCommGroup E] {K : NNReal}
    {f : F → E} (hf : LipschitzWith K f) : Integrable f μ :=
  integrable_comp_of_lipschitz hf IsGaussian.integrable_id

/-- The Fourier transform of the Gaussian. -/
theorem integral_cexp_gaussianMeasure (s : ℝ) (w : F) :
    ∫ y, Complex.exp (2 * π * Complex.I * ⟪w, y⟫_ℝ) ∂gaussianMeasure F s = Real.exp (-π * (s ^ 2 * ‖w‖ ^ 2)) := by
  have h := charFun_gaussianMeasure s ((2 * π) • w)
  rw [charFun_apply, norm_smul, norm_of_nonneg two_pi_pos.le] at h
  convert h using 3
  · rw [real_inner_smul_right, real_inner_comm]
    push_cast
    ring_nf
  · field

end QL
