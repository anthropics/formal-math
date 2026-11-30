/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Places
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Log
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Rat.Floor

/-! TRUSTED; no machine here. The power series of the logarithm and of the exponential function. Readings in textbook
form: `QL/Algo/Readings`. -/

public section

namespace QL

open Finset

/-- The first `n` terms of the power series `ln y = -∑ (1 - y)^i / i`. -/
@[expose] def lnSeries (n : ℕ) (y : ℚ) : ℚ := -∑ i ∈ range n, (1 - y) ^ (i + 1) / (i + 1)

/-- The first `n` terms of the power series `exp x = ∑ x^i / i!`. -/
@[expose] def expSeries (n : ℕ) (x : ℚ) : ℚ := ∑ i ∈ range n, x ^ i / i.factorial

/-- `ln u = ln (u / 2^e) - e ln (1 / 2)` with `1 / 2 < u / 2^e ≤ 1`, within `2^(-b)`. -/
@[expose] def lnWithin (b : ℕ) (u : ℚ) : ℚ :=
  let e := Int.clog 2 u
  let n := b + 1 + (e.natAbs + 1).size
  toPlaces (b + 1) (lnSeries n (u / 2 ^ e) - e * lnSeries n (1 / 2))

end QL
