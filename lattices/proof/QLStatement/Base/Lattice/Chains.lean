/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic

/-! TRUSTED; no machine here. Complete flags and their profiles. -/

public section

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A complete flag `0 = Y₀ ⊂ Y₁ ⊂ … ⊂ Y_n = L`; the terms `Y_i` with `i > n` do not matter. It is a chain of length `n`
(`Consistency.isFullFlag_iff_isChain`). -/
structure IsFullFlag (L : Submodule ℤ F) (Y : ℕ → Submodule ℤ F) : Prop where
  zero : Y 0 = ⊥
  top : Y (latticeRank L) = L
  le : ∀ i < latticeRank L, Y i ≤ Y (i + 1)
  sat : ∀ i ≤ latticeRank L, IsSaturated (Y i) L
  rank : ∀ i ≤ latticeRank L, latticeRank (Y i) = i

/-- The profile `g_i = det Y_i / det Y_{i-1}`, `1 ≤ i ≤ n`. -/
@[expose] noncomputable def profile (Y : ℕ → Submodule ℤ F) (i : ℕ) : ℝ := covolume (Y i) / covolume (Y (i - 1))

end QL.Euclid
