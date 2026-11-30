/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Int.Log

/-! The binary logarithm, rounded up. -/

@[expose] public section

namespace QL

/-- `⌈log₂ t⌉` for `t ≥ 1`, real or rational. -/
def ceilLog {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [FloorRing 𝕜] (t : 𝕜) : ℕ := (Int.clog 2 t).toNat

end QL
