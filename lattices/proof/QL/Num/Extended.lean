/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import QL.Tactic.Small

/-! # The extended nonnegative reals: integers -/

public section

namespace ENNReal

theorem toNat_le_ofReal {z : ℤ} {x : ℝ} (h₀ : 0 ≤ x) (h : z ≤ x) : (z.toNat : ℝ≥0∞) ≤ .ofReal x := by
  rw [← ofReal_natCast, ← Int.cast_natCast, Int.toNat_eq_max, Int.cast_max, Int.cast_zero]
  exact ofReal_le_ofReal (max_le h h₀)

end ENNReal
