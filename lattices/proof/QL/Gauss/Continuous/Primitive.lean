/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import QL.Tactic.Small
import QL.Num.Special.Exp

/-! # The integral of `exp (-a u²)` -/

public section

namespace QL

open Real MeasureTheory Set

variable {a x y : ℝ}

/-- `∫_0^x e^(-a u²) du` -/
@[expose] noncomputable def gaussPrimitive (a x : ℝ) : ℝ := ∫ u in 0..x, exp (-a * u ^ 2)

private theorem intervalIntegrable_gauss (a x y : ℝ) : IntervalIntegrable (fun u => exp (-a * u ^ 2)) volume x y :=
  Continuous.intervalIntegrable (by fun_prop) x y

theorem gaussPrimitive_sub (a x y : ℝ) : gaussPrimitive a y - gaussPrimitive a x = ∫ u in x..y, exp (-a * u ^ 2) :=
  intervalIntegral.integral_interval_sub_left (intervalIntegrable_gauss ..) (intervalIntegrable_gauss ..)

theorem gaussPrimitive_neg (a x : ℝ) : gaussPrimitive a (-x) = -gaussPrimitive a x := by
  have := intervalIntegral.integral_comp_neg (a := 0) (b := x) fun u => exp (-a * u ^ 2)
  simp only [neg_sq, neg_zero] at this
  rw [gaussPrimitive, gaussPrimitive, this, intervalIntegral.integral_symm]

theorem hasDerivAt_gaussPrimitive (a x : ℝ) : HasDerivAt (gaussPrimitive a) (exp (-a * x ^ 2)) x :=
  (Continuous.integral_hasStrictDerivAt (f := fun u => exp (-a * u ^ 2)) (by fun_prop) 0 x).hasDerivAt

theorem continuous_gaussPrimitive (a : ℝ) : Continuous (gaussPrimitive a) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_gaussPrimitive a x).continuousAt

theorem strictMono_gaussPrimitive (a : ℝ) : StrictMono (gaussPrimitive a) :=
  strictMono_of_deriv_pos fun x => (hasDerivAt_gaussPrimitive a x).deriv ▸ exp_pos _

theorem gaussPrimitive_sub_le (ha : 1 / 2 ≤ a) (hx : 2 ≤ x) (h : x ≤ y) :
    gaussPrimitive a y - gaussPrimitive a x ≤ exp (-x) := by
  rw [gaussPrimitive_sub]
  refine (intervalIntegral.integral_mono_on h (intervalIntegrable_gauss ..) (g := fun u => exp (-u))
    (Continuous.intervalIntegrable (by fun_prop) x y)
    fun u hu => exp_le_exp.2 (by nlinarith [hu.1, mul_le_mul_of_nonneg_right ha (sq_nonneg u)])).trans ?_
  rw [intervalIntegral.integral_comp_neg exp, integral_exp]
  linarith [exp_pos (-y)]

theorem abs_gaussPrimitive_sub_le (ha : 0 ≤ a) (x y : ℝ) : |gaussPrimitive a x - gaussPrimitive a y| ≤ |x - y| := by
  have integrand u : ‖exp (-a * u ^ 2)‖ ≤ 1 := (abs_exp _).trans_le (exp_le_one_iff.2 (by nlinarith [sq_nonneg u]))
  simpa [gaussPrimitive_sub] using
    intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x) fun u _ => integrand u

theorem abs_gaussPrimitive_le (ha : 0 ≤ a) (x : ℝ) : |gaussPrimitive a x| ≤ |x| := by
  simpa [gaussPrimitive] using abs_gaussPrimitive_sub_le ha x 0

theorem hasSum_gaussPrimitive (a x : ℝ) :
    HasSum (fun j : ℕ => (-a * x ^ 2) ^ j / j.factorial * (x / (2 * j + 1))) (gaussPrimitive a x) := by
  have := intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume) (a := 0) (b := x)
    (F := fun (j : ℕ) u => (-a * u ^ 2) ^ j / j.factorial) (f := fun u => exp (-a * u ^ 2))
    (fun j _ => (|a| * x ^ 2) ^ j / j.factorial) (fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (fun j => .of_forall fun u hu => ?_) (.of_forall fun _ _ => (hasSum_pow_div_factorial _).summable)
    intervalIntegrable_const (.of_forall fun _ _ => hasSum_pow_div_factorial _)
  · refine this.congr_fun fun j => .symm ?_
    simp only [mul_pow, ← pow_mul, intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_pow]
    simp [pow_succ]
    ring
  · have : u ^ 2 ≤ x ^ 2 := sq_le_sq.2 (by simpa using abs_sub_left_of_mem_uIcc (uIoc_subset_uIcc hu))
    rw [norm_eq_abs, abs_div, abs_pow, abs_mul, abs_neg, abs_sq, Nat.abs_cast]
    gcongr

theorem integral_Iic_gauss (ha : 0 < a) (x : ℝ) :
    ∫ u in Iic x, exp (-a * u ^ 2) = √(π / a) / 2 + gaussPrimitive a x := by
  have hi := integrable_exp_neg_mul_sq ha
  have := integral_comp_neg_Iic 0 fun u => exp (-a * u ^ 2)
  simp only [neg_sq, neg_zero, integral_gaussian_Ioi] at this
  rw [gaussPrimitive, ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn, this]
  ring

end QL
