/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Basic.Real.Basic

/-! TRUSTED; no machine here. Procedures that approximate real numbers. -/

public section

namespace QL

/-- A procedure that approximates `x`. -/
class HasApp (x : ℝ) where
  /-- the approximations -/
  seq : ℕ → ℚ
  spec : ∀ k, |seq k - x| ≤ 2⁻¹ ^ k

/-- The approximation of `x` to `k` binary places. -/
@[expose] def app (x : ℝ) [h : HasApp x] : ℕ → ℚ := h.seq

/-- A rational number between `x` and `x + 2^(1 - k)`. -/
@[expose] def appUp (x : ℝ) [HasApp x] (k : ℕ) : ℚ := app x k + 2⁻¹ ^ k

end QL
