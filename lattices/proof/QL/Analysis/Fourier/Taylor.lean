/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Fourier.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The Taylor polynomials of `e(t)` -/

public section

namespace QL

open Real Finset MeasureTheory
open scoped Nat Interval

/-- The Taylor polynomial of `e(t)` with `p` terms. -/
@[expose] noncomputable def eeTaylor (p : ℕ) (t : ℝ) : ℂ := ∑ k ∈ range p, (2 * π * Complex.I * t) ^ k / k !

/-- The derivative of a remainder is a multiple of the remainder before it. -/
private theorem hasDerivAt_ee_sub_eeTaylor (p : ℕ) (t : ℝ) :
    HasDerivAt (fun t => ee t - eeTaylor (p + 1) t) (2 * π * Complex.I * (ee t - eeTaylor p t)) t := by
  have linear : HasDerivAt (fun t : ℝ => 2 * π * Complex.I * t) (2 * π * Complex.I) t := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul (2 * π * Complex.I)
  have term (k : ℕ) : HasDerivAt (fun t : ℝ => (2 * π * Complex.I * t) ^ (k + 1) / (k + 1)!)
      (2 * π * Complex.I * ((2 * π * Complex.I * t) ^ k / k !)) t := by
    refine ((linear.fun_pow (k + 1)).div_const _).congr_deriv ?_
    have : (k ! : ℂ) ≠ 0 := mod_cast k.factorial_ne_zero
    have : (k + 1 : ℂ) ≠ 0 := mod_cast k.succ_ne_zero
    rw [Nat.factorial_succ, Nat.add_sub_cancel]
    push_cast
    field
  simp only [ee_eq_exp, eeTaylor, sum_range_succ' _ p, pow_zero, mul_sub, mul_sum]
  exact (linear.cexp.congr_deriv (mul_comm ..)).fun_sub ((HasDerivAt.fun_sum fun k _ => term k).add_const _)

/-- The remainder is at most the first term that is left out, by repeated integration. -/
theorem norm_ee_sub_eeTaylor_le (p : ℕ) (t : ℝ) : ‖ee t - eeTaylor p t‖ ≤ |2 * π * t| ^ p / p ! := by
  induction p generalizing t with
  | zero => simp [eeTaylor]
  | succ p ih =>
    have continuous : Continuous fun s => 2 * π * Complex.I * (ee s - eeTaylor p s) := by
      simp only [ee_eq_exp, eeTaylor]
      fun_prop
    have integral : ∫ s in 0..t, 2 * π * Complex.I * (ee s - eeTaylor p s) = ee t - eeTaylor (p + 1) t := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hasDerivAt_ee_sub_eeTaylor p s)
        (continuous.intervalIntegrable ..)]
      simp [eeTaylor, sum_range_succ']
    have slope_le (s : ℝ) : ‖2 * π * Complex.I * (ee s - eeTaylor p s)‖ ≤ (2 * π) ^ (p + 1) / p ! * |s - 0| ^ p :=
      calc _ = 2 * π * ‖ee s - eeTaylor p s‖ := by simp [abs_of_pos pi_pos]
        _ ≤ 2 * π * (|2 * π * s| ^ p / p !) := by gcongr; exact ih s
        _ = _ := by rw [abs_mul, abs_of_pos two_pi_pos, sub_zero]; ring
    have integrable : IntegrableOn (fun s => (2 * π) ^ (p + 1) / p ! * |s - 0| ^ p) (Ι 0 t) :=
      intervalIntegrable_iff.1 (Continuous.intervalIntegrable (by fun_prop) ..)
    calc ‖ee t - eeTaylor (p + 1) t‖ ≤ ∫ s in Ι 0 t, (2 * π) ^ (p + 1) / p ! * |s - 0| ^ p := by
          rw [← integral, intervalIntegral.norm_integral_eq_norm_integral_uIoc]
          exact norm_integral_le_of_norm_le integrable (.of_forall slope_le)
      _ = |2 * π * t| ^ (p + 1) / (p + 1)! := by
          rw [integral_const_mul, integral_pow_abs_sub_uIoc, abs_mul, abs_of_pos two_pi_pos, sub_zero,
            Nat.factorial_succ]
          push_cast
          field

end QL
