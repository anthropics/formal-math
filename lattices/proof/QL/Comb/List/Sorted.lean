/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Finset.Sort
public import QL.Tactic.Small

/-! # Lists that are sorted by a key -/

public section

namespace List

variable {α κ : Type*} [LinearOrder κ] {key : α → κ} {k : κ} {l : List α}

/-- The list in the order of the keys; members with equal keys keep their order. -/
abbrev sortBy (key : α → κ) (l : List α) : List α := l.mergeSort fun a b => key a ≤ key b

theorem pairwise_sortBy : (l.sortBy key).Pairwise fun a b => key a ≤ key b :=
  pairwise_mergeSort' (fun a b => key a ≤ key b) l

/-- Sorting returns the arrangement in which the keys increase. -/
theorem Perm.sortBy_eq {l' : List α} (perm : l ~ l') (increasing : l'.Pairwise fun a b => key a < key b) :
    l.sortBy key = l' := by
  replace perm := (mergeSort_perm l fun a b => key a ≤ key b).trans perm
  have distinct := perm.symm.pairwise (increasing.imp ne_of_lt) fun h => h.symm
  exact perm.eq_of_pairwise (fun a b _ _ h h' => absurd h h'.not_gt)
    ((pairwise_sortBy.and distinct).imp fun h => lt_of_le_of_ne h.1 h.2) increasing

/-- The sort is stable. -/
theorem filter_sortBy {p : α → Bool} (same : ∀ a, p a → key a = k) : (l.sortBy key).filter p = l.filter p := by
  have sub : l.filter p <+ l.sortBy key := sublist_mergeSort (by simpa using fun _ _ _ => le_trans)
    (by simpa using fun _ _ => le_total _ _)
    (pairwise_of_forall_mem_list fun a ha b hb => by simp [same a (mem_filter.1 ha).2, same b (mem_filter.1 hb).2])
    filter_sublist
  replace sub : l.filter p <+ (l.sortBy key).filter p := by simpa using sub.filter p
  exact (sub.eq_of_length ((mergeSort_perm ..).filter p).length_eq.symm).symm

end List

theorem Finset.sort_eq_of_pairwise {α : Type*} {r : α → α → Prop} [DecidableRel r] [IsTrans α r] [Std.Antisymm r]
    [Std.Total r] {s : Finset α} {l : List α} (h : (l : Multiset α) = s.1) (hl : l.Pairwise r) : s.sort r = l :=
  (Multiset.coe_eq_coe.1 ((s.sort_eq r).trans h.symm)).eq_of_pairwise' (s.pairwise_sort r) hl
