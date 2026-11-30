/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.List.FinRange
public import QL.Tactic.Small

/-! # A list is split at a member: `l = u ++ x :: v` -/

public section

namespace List

variable {α : Type*} {l u v : List α} {a x : α} {n : ℕ}

theorem getElem?_of_eq_append_cons (e : l = u ++ x :: v) : l[u.length]? = some x := by simp [e]

theorem range'_eq_append_cons {u v : List ℕ} {s x : ℕ} (e : range' s n = u ++ x :: v) :
    x = s + u.length ∧ u.length < n := by
  have h := getElem?_of_eq_append_cons e
  have lt : u.length < n := by simpa using (List.getElem?_eq_some_iff.1 h).1
  exact ⟨by simpa [getElem?_range' lt, eq_comm] using h, lt⟩

theorem range_eq_append_cons {u v : List ℕ} {x : ℕ} (e : range n = u ++ x :: v) : x = u.length ∧ x < n := by
  have := range'_eq_append_cons (range_eq_range' ▸ e)
  omega

theorem finRange_eq_append_cons {u v : List (Fin n)} {i : Fin n} (e : finRange n = u ++ i :: v) : u.length = i := by
  obtain ⟨_, h⟩ := List.getElem?_eq_some_iff.1 (getElem?_of_eq_append_cons e)
  simp [← h]

/-- A split of the reversed list is a split of the list. -/
theorem exists_of_reverse_eq_append_cons (e : l.reverse = u ++ x :: v) :
    ∃ w, l = w ++ x :: u.reverse ∧ w.length + u.length + 1 = l.length := by
  obtain rfl := reverse_eq_iff.1 e
  exact ⟨v.reverse, by simp, by simp [Nat.add_assoc]⟩

theorem reverse_range'_eq_append_cons {u v : List ℕ} {s x : ℕ} (e : (range' s n).reverse = u ++ x :: v) :
    x + u.length + 1 = s + n ∧ s ≤ x := by
  obtain ⟨w, split, count⟩ := exists_of_reverse_eq_append_cons e
  have := range'_eq_append_cons split
  rw [length_range'] at count
  omega

theorem reverse_range_eq_append_cons {u v : List ℕ} {x : ℕ} (e : (range n).reverse = u ++ x :: v) :
    x + u.length + 1 = n :=
  have ⟨_, split, count⟩ := exists_of_reverse_eq_append_cons e
  (range_eq_append_cons split).1 ▸ count.trans length_range

theorem reverse_finRange_eq_append_cons {u v : List (Fin n)} {i : Fin n} (e : (finRange n).reverse = u ++ i :: v) :
    i + u.length + 1 = n :=
  have ⟨_, split, count⟩ := exists_of_reverse_eq_append_cons e
  finRange_eq_append_cons split ▸ count.trans length_finRange

/-- In a sorted list the members before `x` are those that come before `x` in the order. -/
theorem Pairwise.mem_before {r : α → α → Prop} [Std.Asymm r] (sorted : (u ++ x :: v).Pairwise r)
    (mem : a ∈ u ++ x :: v) : a ∈ u ↔ r a x := by
  obtain ⟨-, rest, between⟩ := pairwise_append.1 sorted
  refine ⟨fun h => between a h x (by simp), fun before => (mem_append.1 mem).resolve_right fun h => ?_⟩
  rcases mem_cons.1 h with rfl | h
  exacts [asymm before before, asymm before (rel_of_pairwise_cons rest h)]

end List
