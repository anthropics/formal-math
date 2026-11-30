/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Injective
public import QL.Comb.List.Fold
public import QLStatement.Base.Data.Members
public import Mathlib.Data.Finset.Sort

/-! # How multisets and finite sets are written

The elements are listed in the order of their encodings. -/

public section

namespace QL

open Finset

variable {α : Type} [Enc α]

/-! ## Multisets -/

instance : IsTrans α encLe := ⟨fun _ _ _ => le_trans (α := BinaryTree)⟩
instance : Std.Total (encLe (α := α)) := ⟨fun _ _ => le_total (α := BinaryTree) _ _⟩
instance [Enc.Injective α] : Std.Antisymm (encLe (α := α)) := ⟨fun _ _ h h' => enc_inj.1 (le_antisymm h h')⟩

/-- The order of the encodings, as a linear order (not an instance). -/
@[expose, reducible] def encOrder (α : Type) [Enc α] [Enc.Injective α] : LinearOrder α := .lift' enc Enc.Injective.inj

theorem enc_of_pairwise {l : List α} (h : l.Pairwise encLe) : enc l = enc (l : Multiset α) := by
  rw [← enc_map_enc]
  refine congrArg enc (List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (List.pairwise_map.2 h) (Multiset.pairwise_sort ..)
    (Multiset.coe_eq_coe.1 ?_))
  rw [Multiset.sort_eq, Multiset.map_coe]

theorem enc_sort [Enc.Injective α] (s : Multiset α) : enc (s.sort encLe) = enc s :=
  (enc_of_pairwise (s.pairwise_sort encLe)).trans (congrArg enc (s.sort_eq _))

/-! ## Finite sets -/

theorem enc_finset (s : Finset α) : enc s = enc ((s.1.map enc).sort (· ≤ ·)) := rfl

variable {s : Finset α} {a : α}

theorem coe_elems (s : Finset α) : (elems s : Multiset α) = s.1 :=
  (Multiset.coe_eq_coe.2 (List.perm_insertionSort ..)).trans s.coe_toList
theorem pairwise_elems (s : Finset α) : (elems s).Pairwise encLe := List.pairwise_insertionSort ..
theorem enc_elems (s : Finset α) : enc (elems s) = enc s :=
  (enc_of_pairwise (pairwise_elems s)).trans (congrArg enc (coe_elems s))
theorem enc_elems_filter (s : Finset α) (P : α → Prop) [DecidablePred P] :
    enc ((elems s).filter P) = enc (s.filter P) :=
  (enc_of_pairwise ((pairwise_elems s).filter _)).trans
    (congrArg enc (by rw [← Multiset.filter_coe, coe_elems, ← filter_val]))
@[simp] theorem mem_elems : a ∈ elems s ↔ a ∈ s := by rw [← Multiset.mem_coe, coe_elems, mem_val]
theorem nodup_elems : (elems s).Nodup := by rw [← Multiset.coe_nodup, coe_elems]; exact s.2
@[simp] theorem length_elems : (elems s).length = #s := by rw [← Multiset.coe_card, coe_elems, card_val]
@[simp] theorem elems_empty : elems (∅ : Finset α) = [] := by simp [elems]

@[to_additive]
theorem prod_elems {M : Type} [CommMonoid M] (s : Finset α) (f : α → M) : ((elems s).map f).prod = ∏ j ∈ s, f j := by
  rw [Finset.prod, ← coe_elems, Multiset.map_coe, Multiset.prod_coe]

theorem Sets.map_val_list (s : Finset α) :
    (Enumeration.list : List s).map Subtype.val = elems s := List.attachWith_map_subtype_val _

@[simp] theorem toFinset_elems [DecidableEq α] (s : Finset α) : (elems s).toFinset = s := by ext; simp

/-! ## Choices -/

theorem mem_of_first? (h : first? s = some a) : a ∈ s := mem_elems.1 (List.mem_of_mem_head? h)
@[simp] theorem first?_eq_none : first? s = none ↔ s = ∅ := by
  rw [first?, List.head?_eq_none_iff, ← List.length_eq_zero_iff, length_elems, card_eq_zero]
theorem exists_first? (h : s.Nonempty) : ∃ a ∈ s, first? s = some a :=
  have ⟨a, e⟩ := Option.ne_none_iff_exists'.1 (first?_eq_none.not.2 h.ne_empty); ⟨a, mem_of_first? e, e⟩

end QL
