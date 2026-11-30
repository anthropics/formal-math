/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Family.Sum
import QL.Analysis.Calculus.Line
import QL.Prob.Distance.Score
import QL.Prob.Measure.Bounded

/-! # The score of a discrete Gaussian whose center moves along a line -/

public section

namespace QL

open Real
open scoped InnerProductSpace

variable {α F : Type} [Nonempty α] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {e : α → F} {s : ℝ}

local notation "D[" c "]" => gaussianLaw fun x => ‖e x - c‖ ^ 2 / s ^ 2

private theorem gaussFamily_line (hs : 0 < s) (c u : F) (t : ℝ) :
    GaussFamily 1 (fun (t : ℝ) y => ‖y - (c + t • u)‖ ^ 2 / s ^ 2) t := by
  simpa only [sub_eq_add_neg] using
    GaussFamily.width (c := fun t : ℝ => -(c + t • u)) contDiffAt_const (by fun_prop) hs.ne'

private theorem hasDerivAt_exponent (c u : F) (t : ℝ) (y : F) :
    HasDerivAt (fun t : ℝ => ‖y - (c + t • u)‖ ^ 2 / s ^ 2) (-(2 / s ^ 2) * ⟪y - (c + t • u), u⟫_ℝ) t :=
  (((hasDerivAt_line c u t).const_sub y).norm_sq.div_const _).congr_deriv (by simp [field])

variable (h : GaussPoints e) (hs : 0 < s)
include h hs

/-- The derivative of the logarithm of a probability is the score minus its mean. -/
theorem hasDerivAt_log_gaussianLaw_center (c u : F) (x₀ : α) (t : ℝ) :
    HasDerivAt (fun t : ℝ => log (D[c + t • u].real x₀))
      (2 * π / s ^ 2 * (⟪e x₀ - (c + t • u), u⟫_ℝ - D[c + t • u].expectation fun x => ⟪e x - (c + t • u), u⟫_ℝ)) t := by
  have family := gaussFamily_line hs c u t
  have mass := family.hasDerivAt_log_gaussianSum h (hasDerivAt_exponent c u t)
  refine ((((hasDerivAt_exponent (s := s) c u t (e x₀)).const_mul (-π)).sub mass).congr_of_eventuallyEq
    ?_).congr_deriv ?_
  · filter_upwards [family.eventually_gaussSummable h] with t ht
    rw [gaussianLaw_real ht, log_div (exp_pos _).ne' (gaussianSum_pos ht).ne', log_exp, Pi.sub_apply]
  · rw [PMF.ex_const_mul]
    ring

end QL
