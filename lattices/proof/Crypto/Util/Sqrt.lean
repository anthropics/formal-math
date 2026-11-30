/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic

/-! # Square roots -/

namespace Crypto

open Real

/-- `√(a + b) ≤ √a + √b`. -/
public theorem sqrt_add_le (a b : ℝ) : √(a + b) ≤ √a + √b :=
  sqrt_le_iff.2 ⟨by positivity, by
    nlinarith [sq_sqrt' (x := a), sq_sqrt' (x := b), le_max_left a 0, le_max_left b 0, sqrt_nonneg a, sqrt_nonneg b]⟩

public theorem inv_sqrt_two_mul_self : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 2⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]

end Crypto
