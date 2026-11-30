/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Order.Floor.Ring

/-! TRUSTED; no machine here. Numbers rounded to binary places. -/

public section

namespace QL

variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K]

/-- The number rounded down to `p` binary places. -/
@[expose] def toPlaces (p : ℕ) (x : K) : K := ⌊x * 2 ^ p⌋ / 2 ^ p

/-- The nearest number with `p` binary places. -/
@[expose] def nearPlaces (p : ℕ) (x : K) : K := toPlaces p (x + 2⁻¹ ^ (p + 1))

end QL
