/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Comb.List.Blocks
import QL.Data.Index.List
public import QL.Poly.Tactic.Derive

/-! # Polynomial time: a list is cut into pieces -/

public section

namespace QL

export List (chunk chunks)

variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {m k j : Γ.ι → ℕ} {l : ∀ i, List (α i)}

@[poly] theorem Poly.chunk (hk : Poly Γ k) (hj : Poly Γ j) (hl : Poly Γ l) :
    Poly Γ fun i => chunk (k i) (j i) (l i) := list_take hk (list_drop (hj.nat_mul hk) hl)

@[poly] theorem Poly.chunks (hm : PolyU Γ m) (hk : Poly Γ k) (hl : Poly Γ l) :
    Poly Γ fun i => chunks (m i) (k i) (l i) := by
  refine (list_map (list_range hm) (.chunk hk.weaken .var hl.weaken)).resize
    ((hl.leafCount.add hm.bd).of_le fun i => ?_)
  simpa [← List.chunks_eq_splitLengths, List.chunks] using leafCount_splitLengths_le (.replicate (m i) (k i)) (l i)

end QL
