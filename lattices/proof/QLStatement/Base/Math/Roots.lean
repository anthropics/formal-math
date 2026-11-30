/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.NthRoot.Defs
public import Mathlib.Data.Rat.Floor

/-! TRUSTED; no machine here. Roots, rounded up. -/

public section

namespace QL

/-- `⌈√q⌉` -/
@[expose] def ceilSqrt (q : ℚ) : ℕ := if q ≤ 0 then 0 else (⌈q⌉₊ - 1).sqrt + 1

/-- The least positive integer whose square is at least `q`. -/
@[expose] def sqrtUp (q : ℚ) : ℕ := max 1 (ceilSqrt q)

/-- A rational number in `(y, (1 + 1/p) y]`, from `L = y^a` (`Consistency.rootAbove_spec`). -/
@[expose] def rootAbove (L : ℚ) (a p : ℕ) : ℚ :=
  (a.nthRoot ⌊L * (L.den * p : ℕ) ^ a⌋₊ + 1 : ℕ) / (L.den * p : ℕ)

end QL
