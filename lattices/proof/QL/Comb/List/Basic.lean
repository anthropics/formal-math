/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import QL.Tactic.Small
import Batteries.Data.BitVec.Basic
import Mathlib.Data.Nat.Bitwise

/-! # Lists: entries, halves, lists given by functions, filters -/

public section

namespace List

variable {α β : Type*} {l : List α} {a d : α} {i j n : ℕ}

/-! ## Entries -/

theorem getD_mem_cons (l : List α) (j : ℕ) (d : α) : l.getD j d ∈ d :: l := by
  rcases lt_or_ge j l.length with h | h
  · exact mem_cons_of_mem d (getD_eq_getElem l d h ▸ getElem_mem h)
  · exact (getD_eq_default l d h).symm ▸ mem_cons_self

theorem getD_of_forall {p : α → Prop} (h : ∀ a ∈ l, p a) (hd : p d) (j : ℕ) : p (l.getD j d) :=
  forall_mem_cons.2 ⟨hd, h⟩ _ (getD_mem_cons l j d)

theorem getD_map_range (f : ℕ → α) (h : j < n) (d : α) : ((range n).map f).getD j d = f j := by simp [h]

theorem idxOf_map [DecidableEq α] [DecidableEq β] {e : α → β} (he : e.Injective) (l : List α) (x : α) :
    (l.map e).idxOf (e x) = l.idxOf x := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [idxOf_cons, ih, he.eq_iff]

theorem idxOf_ofFn [DecidableEq α] {e : Fin n → α} (he : e.Injective) (i : Fin n) : (ofFn e).idxOf (e i) = i := by
  rw [ofFn_eq_map, idxOf_map he, idxOf_finRange]

theorem takeD_of_length_le (h : l.length ≤ n) : l.takeD n d = l ++ replicate (n - l.length) d := by
  induction l generalizing n with
  | nil => simp
  | cons a l ih => obtain _ | n := n <;> simp_all

theorem takeD_eq_take_append (d : α) (l : List α) : l.takeD n d = (l ++ replicate n d).take n := by
  obtain h | h := le_total n l.length
  · rw [takeD_eq_take d h, take_append_of_le_length h]
  · simp [takeD_of_length_le h, take_append, take_of_length_le h]

theorem takeD_of_length_eq (h : l.length = n) : l.takeD n d = l := by simp [takeD_of_length_le h.le, h]

theorem getD_takeD (h : i < n) : (l.takeD n d).getD i d = l.getD i d := by
  rw [takeD_eq_take_append]
  grind

theorem map_getD_range' (l : List α) (a n : ℕ) (d : α) : (range' a n).map (l.getD · d) = (l.drop a).takeD n d :=
  ext_getElem (by simp) fun i h h' => by
    rw [← getD_eq_getElem _ d h', getD_takeD (by simpa using h)]; simp

theorem map_getD_range : (range n).map (l.getD · d) = l.takeD n d := range_eq_range' ▸ map_getD_range' l 0 n d

theorem map_getD_range_length : (range l.length).map (l.getD · d) = l := map_getD_range.trans (takeD_of_length_eq rfl)

theorem filterMap_range_getElem? (l : List α) (a n : ℕ) :
    (range n).filterMap (fun i => l[a + i]?) = (l.drop a).take n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [range_succ, filterMap_append, ih, take_add_one, getElem?_drop]
    cases h : l[a + n]? <;> simp [h]

theorem flatMap_range_getElem? (h : l.length ≤ n) : (range n).flatMap (l[·]?.toList) = l := by
  simpa [filterMap_eq_flatMap_toList, take_of_length_le h] using filterMap_range_getElem? l 0 n

/-! ## Halves -/

/-- The first half, with the member in the middle. -/
abbrev firstHalf (l : List α) : List α := l.take ((l.length + 1) / 2)

/-- The second half. -/
abbrev secondHalf (l : List α) : List α := l.drop ((l.length + 1) / 2)

theorem length_secondHalf_le (l : List α) : l.secondHalf.length ≤ (l.length + 1) / 2 := by
  rw [length_drop]
  omega

/-! ## Lists given by functions -/

theorem exists_ofFn (h : l.length = n) : ∃ f : Fin n → α, ofFn f = l := h ▸ ⟨l.get, ofFn_get l⟩

theorem map_range_eq_ofFn (n : ℕ) (f : ℕ → α) : (range n).map f = ofFn fun i : Fin n => f i :=
  ext_getElem (by simp) (by simp)

theorem exists_map_eq {f : α → β} {l : List β} (h : ∀ y ∈ l, ∃ x, f x = y) : ∃ u : List α, u.map f = l :=
  (Set.range_list_map f).ge h

theorem mapIdx_const (g : α → β) (l : List α) : (l.mapIdx fun _ => g) = l.map g :=
  ext_getElem (by simp) (by simp)

/-! ## Tests and filters -/

theorem all_congr_mem {p q : α → Bool} (h : ∀ a ∈ l, p a = q a) : l.all p = l.all q := by
  induction l <;> simp_all

theorem flatMap_ite (q : α → Bool) (l : List α) :
    (l.flatMap fun x => if q x then [x] else []) = l.filter q := by
  induction l <;> simp [filter_cons, *]
  split <;> simp

theorem nodup_flatMap_of_key {f : α → List β} (key : β → α) (hl : l.Nodup) (nd : ∀ a ∈ l, (f a).Nodup)
    (h : ∀ a ∈ l, ∀ b ∈ f a, key b = a) : (l.flatMap f).Nodup :=
  nodup_flatMap.2 ⟨nd, hl.pairwise_of_forall_ne fun a ha a' ha' ne _ hb hb' =>
    ne ((h a ha _ hb).symm.trans (h a' ha' _ hb'))⟩

end List
