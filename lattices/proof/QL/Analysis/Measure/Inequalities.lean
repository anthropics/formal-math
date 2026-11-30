/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import QL.Tactic.Small
import Mathlib.Analysis.Convex.Integral
import QL.Analysis.Measure.Integrable

/-! # Inequalities for integrals: Jensen, Cauchy-Schwarz -/

public section

open Real
open scoped ENNReal

namespace MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}

/-! ## Jensen's inequality for the exponential function -/

theorem exp_integral_le [IsProbabilityMeasure μ] (hf : Integrable f μ) (hexp : Integrable (fun x => exp (f x)) μ) :
    exp (∫ x, f x ∂μ) ≤ ∫ x, exp (f x) ∂μ :=
  convexOn_exp.map_integral_le continuousOn_exp isClosed_univ (.of_forall fun _ => trivial) hf hexp

/-- For a centered variable, whose exponential need not be integrable. -/
theorem one_le_lintegral_exp [IsProbabilityMeasure μ] (hf : Integrable f μ) (h0 : ∫ x, f x ∂μ = 0) :
    1 ≤ ∫⁻ x, .ofReal (exp (f x)) ∂μ :=
  calc 1 = ENNReal.ofReal (∫ x, (f x + 1) ∂μ) := by simp [integral_add hf (integrable_const 1), h0]
    _ ≤ ∫⁻ x, .ofReal (f x + 1) ∂μ := ofReal_integral_le (hf.add (integrable_const 1))
    _ ≤ _ := lintegral_mono fun x => ENNReal.ofReal_le_ofReal (add_one_le_exp _)

/-! ## The Cauchy-Schwarz inequality -/

/-- The Cauchy-Schwarz inequality. -/
theorem sq_integral_mul_le (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, f x * g x ∂μ) ^ 2 ≤ (∫ x, f x ^ 2 ∂μ) * ∫ x, g x ^ 2 ∂μ := by
  have holder : ∫ x, |f x * g x| ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) := by
    simpa [sqrt_eq_rpow] using
      integral_mul_norm_le_Lp_mul_Lq (f := f) (g := g) .two_two (by simpa using hf) (by simpa using hg)
  refine (sq_le_sq.2 ((abs_integral_le_integral_abs.trans holder).trans (le_abs_self _))).trans_eq ?_
  rw [mul_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]

@[inherit_doc sq_integral_mul_le]
theorem integral_mul_le_sqrt_mul_sqrt (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, f x * g x ∂μ ≤ √(∫ x, f x ^ 2 ∂μ) * √(∫ x, g x ^ 2 ∂μ) :=
  (le_sqrt_of_sq_le (sq_integral_mul_le hf hg)).trans_eq (sqrt_mul (by positivity) _)

/-- The Cauchy-Schwarz inequality for a mean. -/
theorem integral_le_sqrt [IsProbabilityMeasure μ] (hg : MemLp g 2 μ) : ∫ x, g x ∂μ ≤ √(∫ x, g x ^ 2 ∂μ) := by
  simpa using integral_mul_le_sqrt_mul_sqrt hg (memLp_const 1)

theorem integral_abs_le_sqrt [IsProbabilityMeasure μ] (hg : MemLp g 2 μ) : ∫ x, |g x| ∂μ ≤ √(∫ x, g x ^ 2 ∂μ) := by
  simpa using integral_le_sqrt hg.abs

/-- The Cauchy-Schwarz inequality for the part of an integral on a set. -/
theorem sq_setIntegral_le [IsFiniteMeasure μ] (hg : MemLp g 2 μ) (A : Set α) :
    (∫ x in A, g x ∂μ) ^ 2 ≤ (∫ x, g x ^ 2 ∂μ) * μ.real A :=
  calc (∫ x in A, g x ∂μ) ^ 2 ≤ (∫ x in A, g x ^ 2 ∂μ) * μ.real A := by
        simpa using sq_integral_mul_le (hg.restrict A) (memLp_const 1)
    _ ≤ _ := mul_le_mul_of_nonneg_right
        (setIntegral_le_integral hg.integrable_sq (.of_forall fun _ => sq_nonneg _)) measureReal_nonneg

end MeasureTheory
