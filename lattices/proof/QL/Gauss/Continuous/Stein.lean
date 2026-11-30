/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Line
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import QL.Analysis.Calculus.Line

/-! # Gaussian integration by parts -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Real Common
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {f f' : E → ℝ} {v : E} {s : ℝ}

/-- `E[f(x) ⟨v, x⟩] = (s²/2π) E[∂_v f(x)]` -/
theorem stein_gaussianMeasure (hs : 0 < s) (h : ∀ x, HasLineDerivAt ℝ f (f' x) x v)
    (hf : Integrable f (gaussianMeasure E s)) (hf' : Integrable f' (gaussianMeasure E s))
    (hv : Integrable (fun x => f x * ⟪v, x⟫) (gaussianMeasure E s)) :
    ∫ x, f x * ⟪v, x⟫ ∂gaussianMeasure E s = s ^ 2 / (2 * π) * ∫ x, f' x ∂gaussianMeasure E s := by
  rw [integrable_gaussianMeasure_iff hs] at hf hf' hv
  rw [integral_gaussianMeasure hs, integral_gaussianMeasure hs]
  generalize s ^ Module.finrank ℝ E = c at *
  have density (x : E) : HasLineDerivAt ℝ (fun x => gaussianWeight s x / c)
      (-(2 * π / s ^ 2) * (gaussianWeight s x / c * ⟪v, x⟫)) x v := by
    refine (((((hasDerivAt_line x v (0 : ℝ)).norm_sq.div_const (s ^ 2)).const_mul (-π)).exp).div_const c).congr_deriv ?_
    simp [real_inner_comm, gaussianWeight]
    ring
  have parts := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (B := .mul ℝ ℝ)
    (by simpa [mul_assoc, mul_comm ⟪v, _⟫] using hv.const_mul (2 * π / s ^ 2)) hf' hf (fun x _ => density x)
    fun x _ => h x
  simp only [ContinuousLinearMap.mul_apply', mul_assoc, integral_const_mul, neg_mul, integral_neg, neg_neg] at parts
  simp only [smul_eq_mul, parts, mul_comm (f _)]
  field

/-- For the standard Gaussian measure and a function of mild growth. -/
theorem stein_stdGaussian (h : ∀ x, HasLineDerivAt ℝ f (f' x) x v) (cont : Continuous f) (mild : Mild f)
    (hf' : Integrable f' (stdGaussian E)) : ∫ x, f x * ⟪v, x⟫ ∂stdGaussian E = ∫ x, f' x ∂stdGaussian E := by
  rw [← gaussianMeasure_sqrt_two_pi] at *
  rw [stein_gaussianMeasure (by positivity) h (mild.integrable (by fun_prop)) hf'
    (Mild.integrable (by fun_prop) (by fun_prop)), sq_sqrt two_pi_pos.le, div_self two_pi_pos.ne', one_mul]

/-! ## The line -/

/-- `E[x f(x)] = v E[f'(x)]` for the variance `v`. -/
theorem stein_gaussianReal {v : NNReal} {f f' : ℝ → ℝ} (deriv : ∀ x, HasDerivAt f (f' x) x)
    (hf : Integrable f (gaussianReal 0 v)) (hf' : Integrable f' (gaussianReal 0 v))
    (hx : Integrable (fun x => x * f x) (gaussianReal 0 v)) :
    ∫ x, x * f x ∂gaussianReal 0 v = v * ∫ x, f' x ∂gaussianReal 0 v := by
  obtain rfl | hv := eq_or_ne v 0
  · simp
  rw [gaussianReal_eq_gaussianMeasure] at *
  have line (x) : HasLineDerivAt ℝ f (f' x) x 1 := by simpa using (deriv x).hasFDerivAt.hasLineDerivAt 1
  have parts := stein_gaussianMeasure (by positivity) line hf hf' (by simpa [mul_comm] using hx)
  rw [sq_sqrt (by positivity), mul_div_cancel_left₀ _ two_pi_pos.ne'] at parts
  simpa [mul_comm] using parts

theorem integrable_pow_gaussianReal (v : NNReal) (n : ℕ) : Integrable (fun x : ℝ => x ^ n) (gaussianReal 0 v) :=
  Mild.integrable (by fun_prop) (by fun_prop)

/-- The recurrence for the moments. -/
theorem integral_pow_add_two_gaussianReal (v : NNReal) (n : ℕ) :
    ∫ x, x ^ (n + 2) ∂gaussianReal 0 v = (n + 1) * v * ∫ x, x ^ n ∂gaussianReal 0 v := by
  have parts := stein_gaussianReal (hasDerivAt_pow (n + 1)) (integrable_pow_gaussianReal v _)
    ((integrable_pow_gaussianReal v _).const_mul _)
    (by simpa only [← pow_succ'] using integrable_pow_gaussianReal v (n + 2))
  simpa [← pow_succ', integral_const_mul, mul_assoc, mul_left_comm] using parts

end QL
