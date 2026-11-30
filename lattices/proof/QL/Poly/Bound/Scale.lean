/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ENat.Monoid
import Mathlib.Tactic.Ring

/-! # Bounds `a (x + 1)` in `ℕ∞` -/

public section

namespace QL

theorem scale_mono {a b : ℕ} (h : a ≤ b) (x : ℕ∞) : a * (x + 1) ≤ b * (x + 1) := by gcongr

theorem le_scale (a : ℕ) (x : ℕ∞) : a ≤ a * (x + 1) := le_mul_of_one_le_right' le_add_self

theorem scale_add (a b : ℕ) (x : ℕ∞) : a * (x + 1) + b * (x + 1) = (a + b : ℕ) * (x + 1) := by push_cast; ring

theorem scale_scale {a b : ℕ} {x y : ℕ∞} (h : x ≤ b * (y + 1)) : a * (x + 1) ≤ (a * (b + 1) : ℕ) * (y + 1) := by
  have succ_le : x + 1 ≤ (b + 1) * (y + 1) := by
    rw [add_mul, one_mul]
    exact add_le_add h le_add_self
  push_cast
  rw [mul_assoc]
  gcongr

end QL
