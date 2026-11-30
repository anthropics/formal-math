/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Circuit.Wiring.Numbers
import QL.Comb.List.Basic
import QL.Comb.List.Fold

/-! # Well-formed circuits -/

public section

namespace QL.Circuit

variable {G : Type} {C : Circuit G} {fan : G → ℕ}
  {g : G} {n m a : ℕ}

theorem Wire.Below.mono {w : Wire} {n' m'} (h : w.Below n m) (hn : n ≤ n') (hm : m ≤ m') : w.Below n' m' := by
  cases w <;> simp_all [Wire.Below] <;> omega

theorem below_slot (n i : ℕ) : (slot n i).Below n m := by unfold slot; split <;> simp [Wire.Below, *]

theorem WellFormed.fanIn (hC : C.WellFormed fan) : ∀ g ∈ C.gates, g.2.length = fan g.1 := fun g hg => by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg; exact (hC.gates j hj).1

end QL.Circuit
