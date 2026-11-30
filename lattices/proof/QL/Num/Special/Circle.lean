/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QL.Tactic.Small
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # The function `exp (i x)`: chords -/

public section

/-- A chord of the unit circle is at most as long as its arc. -/
theorem Complex.norm_exp_mul_I_sub_le (α β : ℝ) : ‖exp (α * I) - exp (β * I)‖ ≤ |α - β| :=
  calc ‖exp (α * I) - exp (β * I)‖ = ‖exp (β * I) * (exp (I * (α - β : ℝ)) - 1)‖ := by
        rw [mul_sub, ← exp_add, mul_one]
        push_cast
        ring_nf
    _ = ‖exp (I * (α - β : ℝ)) - 1‖ := by rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
    _ ≤ |α - β| := Real.norm_exp_I_mul_ofReal_sub_one_le
