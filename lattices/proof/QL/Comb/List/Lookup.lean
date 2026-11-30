/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.List.Dedup
public import QL.Tactic.Small

/-! # Association lists -/

public section

namespace List

variable {α κ : Type*} [BEq κ] [LawfulBEq κ] {t : List (κ × α)} {i j : κ} {a : α}

theorem lookup_cons_ne (h : j ≠ i) : ((i, a) :: t).lookup j = t.lookup j := by
  simp [lookup_cons, beq_false_of_ne h]

theorem lookup_cons_eq_ite [DecidableEq κ] (i j : κ) (a : α) (t : List (κ × α)) :
    ((i, a) :: t).lookup j = if j = i then some a else t.lookup j := by
  split_ifs with h
  · simp [h]
  · exact lookup_cons_ne h

theorem lookup_zip {keys : List κ} (h : i ∈ keys) (l : List α) : (keys.zip l).lookup i = l[keys.idxOf i]? := by
  induction keys generalizing l with
  | nil => simp at h
  | cons a keys ih => cases l <;> grind

theorem lookup_positions (l : List α) (j : ℕ) : ((range l.length).zip l).lookup j = l[j]? := by
  obtain h | h := Nat.lt_or_ge j l.length
  · have place := nodup_range.idxOf_getElem j (h.trans_eq length_range.symm)
    rw [getElem_range] at place
    rw [lookup_zip (mem_range.2 h), place]
  · rw [getElem?_eq_none h, lookup_eq_none_iff]
    exact fun p hp => by have := mem_range.1 (of_mem_zip hp).1; simp; omega

omit [LawfulBEq κ] in
theorem lookup_eq_head?_filter (t : List (κ × α)) (i : κ) : t.lookup i = (t.filter (i == ·.1)).head?.map (·.2) := by
  induction t <;> grind

end List
