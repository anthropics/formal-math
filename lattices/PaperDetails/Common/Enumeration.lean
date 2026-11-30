/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
public import Mathlib.Data.List.NodupEquivFin

/-! Bits, sums and options as index types; counting and numbering an index type. -/

@[expose] public section

namespace QL.Enumeration

variable (ι : Type) [Enumeration ι]

instance : Enumeration Bool := ⟨[false, true], by simp, by simp⟩

instance {κ : Type} [Enumeration κ] : Enumeration (ι ⊕ κ) where
  list := list.map .inl ++ list.map .inr
  nodup := (nodup.map Sum.inl_injective).append (nodup.map Sum.inr_injective) (by simp [List.disjoint_left])
  complete := by simp

/-- The number of elements. -/
def card : ℕ := (list : List ι).length

/-- The element at a position. -/
noncomputable def equiv : Fin (card ι) ≃ ι := by
  classical exact List.Nodup.getEquivOfForallMemList _ nodup complete

instance instOption : Enumeration (Option ι) where
  list := none :: list.map some
  nodup := by simpa using nodup.map (Option.some_injective ι)
  complete i := by cases i <;> simp

end QL.Enumeration
