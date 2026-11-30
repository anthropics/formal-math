/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Finset.Image

/-! Connected components of a relation on a finite set. The word has its meaning for relations
that are symmetric on the set; for others `compOf` is the set of the elements that are reached. -/

@[expose] public section

namespace QL

open Finset Relation

variable {α : Type}

/-- The relation `r` between elements of `s`. -/
def RelIn (s : Finset α) (r : α → α → Prop) (a b : α) : Prop := a ∈ s ∧ b ∈ s ∧ r a b

/-- `b` is reached from `a` by a chain of `r`-steps inside `s`. -/
abbrev Linked (s : Finset α) (r : α → α → Prop) : α → α → Prop := ReflTransGen (RelIn s r)

open Classical in
/-- The elements of `s` that are reached from `t` by `r`-steps inside `s`. -/
noncomputable def closureIn (s : Finset α) (r : α → α → Prop) (t : Finset α) : Finset α :=
  {b ∈ s | ∃ a ∈ t, Linked s r a b}

/-- The connected component of `a`. -/
noncomputable def compOf (s : Finset α) (r : α → α → Prop) (a : α) : Finset α := closureIn s r {a}

open Classical in
/-- The connected components of `r` on `s`. -/
noncomputable def comps (s : Finset α) (r : α → α → Prop) : Finset (Finset α) := s.image (compOf s r)

end QL
