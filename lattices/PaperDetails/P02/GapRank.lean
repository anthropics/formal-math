/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Notation

/-! Paper 2: the rank of the instances of GapSVP in the last sentence of Corollary 18.2. -/

@[expose] public section

namespace QL.P02

/-- The number `m` for `γ ≤ n^a` in the proof of Corollary 18.2: `4 (a + 2) n` for `n ≥ n₀`, and `M n` otherwise. -/
def gapRank (a n₀ M n : ℕ) : ℕ := if n₀ ≤ n then 4 * (a + 2) * n else M * n

end QL.P02
