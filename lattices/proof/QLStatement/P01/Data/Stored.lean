/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Size

/-! TRUSTED; no machine here. Paper 1, (Sampler) of Section 9.3: the length of the string that `𝒜₀` computes. -/

public section

namespace QL.IntLat

/-- The output of `𝒜₀` on a Gram matrix of dimension `D` and of `β` bits is a string of `D²` times this number of
words. The exponents `e₀` are free, so every length `2^O(log² D) β^O(1)` is covered, `T(D, β)` among them. -/
@[expose] def storedWords (e₀ : ℕ × ℕ) (D β : ℕ) : ℕ := 2 ^ (e₀.1 * D.size ^ 2) * β ^ e₀.2

end QL.IntLat
