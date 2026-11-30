/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Basic.Real.Basic

/-! Rounding from `ℤ_q` to `ℤ_p`. -/

@[expose] public section

namespace QL.Lwe

variable {q : ℕ}

/-- `⌊y⌉_p`: the number `p ȳ / q`, rounded to the nearest integer and reduced modulo `p`. -/
def roundMod (p : ℕ) (y : ZMod q) : ZMod p := ((2 * p * y.val + q) / (2 * q) : ℕ)

end QL.Lwe
