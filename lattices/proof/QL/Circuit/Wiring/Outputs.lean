/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Circuit.Wiring.Values
import QL.Comb.List.Blocks
import QL.Comb.List.Related

/-! # The value of the wire of an input -/

public section

namespace QL.Circuit

variable {α : Type} {cst : Bool → α}
  {x y v : List α}
  {n : ℕ}

/-- Only the first `n` inputs are read. -/
theorem value_slot (h : x.length = n) (y : List α) (i : ℕ) :
    (slot n i).value cst (x ++ y) v = x.getD i (cst false) := by
  unfold slot
  split <;> simp_all [Wire.value, List.getElem?_append_left]

end QL.Circuit
