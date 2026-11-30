/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Size.List
public import QL.Tree.Sets

/-! # The sizes of multisets and finite sets -/

public section

namespace QL

open Finset

variable {α : Type} [Enc α]

section
variable {s : Multiset α}

theorem leafCount_multiset (s : Multiset α) : leafCount s = (s.map leafCount).sum + 1 := by
  change leafCount ((s.map enc).sort (· ≤ ·)) = _
  rw [leafCount_list, ← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]; rfl

theorem leafCount_coe_multiset (l : List α) : leafCount (l : Multiset α) = leafCount l := by
  simp [leafCount_multiset, leafCount_list]

theorem leafCount_multiset_le {k : ℕ} (h : ∀ a ∈ s, leafCount a ≤ k) : leafCount s ≤ s.card * k + 1 := by
  induction s using Quotient.inductionOn; exact (leafCount_coe_multiset _).trans_le (leafCount_le_mul h)

end

variable {s t : Finset α} {a : α}

theorem leafCount_elems (s : Finset α) : leafCount (elems s) = leafCount s := congrArg BinaryTree.size (enc_elems s)

theorem leafCount_finset (s : Finset α) : leafCount s = ∑ a ∈ s, leafCount a + 1 := leafCount_multiset s.1

theorem card_lt_leafCount_finset (s : Finset α) : #s < leafCount s := by
  rw [← leafCount_elems, ← length_elems]; exact length_lt_leafCount _

theorem leafCount_le_of_mem_finset (h : a ∈ s) : leafCount a ≤ leafCount s :=
  leafCount_elems s ▸ leafCount_le_of_mem (mem_elems.2 h)

theorem leafCount_le_of_subset (h : s ⊆ t) : leafCount s ≤ leafCount t := by
  rw [leafCount_finset, leafCount_finset]; exact Nat.succ_le_succ (sum_le_sum_of_subset h)

theorem leafCount_le_card_mul {k : ℕ} (h : ∀ a ∈ s, leafCount a ≤ k) : leafCount s ≤ #s * k + 1 :=
  leafCount_multiset_le (s := s.1) h

theorem leafCount_finset_le_enum [Enumeration α] (s : Finset α) :
    leafCount s ≤ leafCount (Enumeration.list : List α) := by
  have sub : (elems s).Subperm Enumeration.list := nodup_elems.subperm fun a _ => Enumeration.complete a
  obtain ⟨l, perm, hl⟩ := sub
  rw [← leafCount_elems, ← leafCount_perm perm]
  exact leafCount_le_of_sublist hl

end QL
