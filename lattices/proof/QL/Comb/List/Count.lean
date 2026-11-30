/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Nat.Nth
public import QL.Tactic.Small
import QL.Comb.List.Basic

/-! # Counts of the members of a list -/

public section

namespace List

variable {α : Type*} {l : List α} {n : ℕ}

theorem countP_ofFn (f : Fin n → α) (p : α → Bool) :
    (ofFn f).countP p = (Finset.univ.filter fun i => p (f i)).card := by
  induction n with
  | zero => simp
  | succ n ih => rw [ofFn_succ, countP_cons, ih, Fin.card_filter_univ_succ', Nat.add_comm]

theorem countP_eq_card (p : α → Bool) (l : List α) :
    l.countP p = ((Finset.range l.length).filter fun i => l[i]?.any p).card := by
  induction l with
  | nil => simp
  | cons a l ih => simp [Finset.card_filter, Finset.sum_range_succ', countP_cons, ih, -Finset.sum_boole]

/-- A sublist is too long to avoid all members with `p`. -/
theorem Sublist.exists_of_lt_countP {t : List α} {p : α → Bool} (sub : t <+ l)
    (h : l.length < l.countP p + t.length) : ∃ x ∈ t, p x := by
  by_contra! absent
  have all : t.countP (¬p ·) = t.length := countP_eq_length.2 (by simpa using absent)
  have fewer : t.countP (¬p ·) ≤ l.countP (¬p ·) := sub.countP_le
  have total := length_eq_countP_add_countP p (l := l)
  omega

end List
