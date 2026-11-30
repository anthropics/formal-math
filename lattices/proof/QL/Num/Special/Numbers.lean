/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QL.Tactic.Small
import Mathlib.Analysis.Real.Pi.Bounds
import QL.Num.Interval.Tactic

/-! # Numerical bounds with `π`, `e` and roots -/

public section

namespace Real

variable {x : ℝ}

theorem sqrt_two_pi_bounds : 2.5 < √(2 * π) ∧ √(2 * π) < 2.51 := by interval

theorem exp_pi_bounds : 23.13 < exp π ∧ exp π < 24 := by interval

theorem exp_neg_pi_mul_le (h : 1 ≤ x) : exp (-π * x) ≤ 1 / 23 := by interval

theorem sqrt_two_pi_exp_bounds : 4.13 < √(2 * π * exp 1) ∧ √(2 * π * exp 1) < 4.14 := by interval

theorem one_add_sqrt_sq_le (hx : 1 ≤ x) : (1 + √(2 * x)) ^ 2 ≤ 2 * π * x := by
  nlinarith [sq_sqrt (show 0 ≤ 2 * x by linarith), sq_nonneg (1 - √(2 * x)), pi_gt_three]

end Real
