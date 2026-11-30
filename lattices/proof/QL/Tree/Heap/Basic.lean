/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup

/-! # Trees on a heap

A heap is a list of cells, each with two pointers to older cells. -/

public section

namespace QL

open QL.BinaryTree

/-- The cells, the newest first. -/
abbrev Heap : Type := List (ℕ × ℕ)

namespace Heap

variable {h : Heap} {p q : ℕ} {x : ℕ × ℕ}

/-- The tree at the pointer `p`: `0` is `nil`, and `p ≥ 1` is the `p`-th oldest cell. -/
@[expose] def tree : Heap → ℕ → BinaryTree
  | [], _ => .nil
  | x :: h, p => if p = h.length + 1 then tree h x.1 ⫶ tree h x.2 else tree h p

/-- Every cell points to older cells. -/
@[expose] def Ordered : Heap → Prop
  | [] => True
  | x :: h => x.1 ≤ h.length ∧ x.2 ≤ h.length ∧ Ordered h

/-- The cell at the pointer `p`. -/
@[expose] def cell (h : Heap) (p : ℕ) : ℕ × ℕ := h.getD (h.length - p) (0, 0)

/-- The pointer to the next new cell. -/
@[expose] def top (h : Heap) : ℕ := h.length + 1

theorem tree_append (hp : p ≤ h.length) (g : Heap) : tree (g ++ h) p = tree h p := by
  induction g with
  | nil => rfl
  | cons x g ih => rw [List.cons_append, tree, ite_eq_right (by simp; omega), ih]

theorem tree_cons (hp : p ≤ h.length) : tree (x :: h) p = tree h p := tree_append hp [x]

theorem tree_top : tree (x :: h) (top h) = tree h x.1 ⫶ tree h x.2 := ite_eq_left rfl

theorem tree_eq_nil (hp : p ≤ h.length) : tree h p = .nil ↔ p = 0 := by
  induction h with
  | nil => simpa [tree] using hp
  | cons x h ih =>
    rw [tree]
    split_ifs with e
    · simp [e]
    · exact ih (by simp at hp; omega)

@[simp] theorem tree_zero : tree h 0 = .nil := (tree_eq_nil h.length.zero_le).2 rfl

theorem cell_cons (hp : p ≤ h.length) : cell (x :: h) p = cell h p := by simp [cell, Nat.succ_sub hp]

@[simp] theorem cell_top : cell (x :: h) (top h) = x := by simp [cell, top]

theorem Ordered.le (ordered : Ordered h) : ∀ x ∈ h, x.1 ≤ h.length ∧ x.2 ≤ h.length := by
  induction h with
  | nil => nofun
  | cons y h ih =>
    refine List.forall_mem_cons.2 ⟨⟨ordered.1.trans (Nat.le_succ _), ordered.2.1.trans (Nat.le_succ _)⟩, fun x hx => ?_⟩
    exact (ih ordered.2.2 x hx).imp Nat.le_succ_of_le Nat.le_succ_of_le

/-- A cell points to older cells and joins their trees. -/
theorem Ordered.tree_cell (ordered : Ordered h) (pos : 0 < p) (hp : p ≤ h.length) :
    (cell h p).1 < p ∧ (cell h p).2 < p ∧ tree h p = tree h (cell h p).1 ⫶ tree h (cell h p).2 := by
  induction h with
  | nil => simp at hp; omega
  | cons x h ih =>
    obtain rfl | lt := (show p ≤ top h from hp).eq_or_lt
    · rw [cell_top, tree_top, tree_cons ordered.1, tree_cons ordered.2.1]
      exact ⟨Nat.lt_succ_of_le ordered.1, Nat.lt_succ_of_le ordered.2.1, rfl⟩
    · have le : p ≤ h.length := Nat.le_of_lt_succ lt
      obtain ⟨left, right, join⟩ := ih ordered.2.2 le
      rw [cell_cons le, tree_cons le, tree_cons (left.le.trans le), tree_cons (right.le.trans le)]
      exact ⟨left, right, join⟩

theorem cell_spec (ordered : Ordered h) (hp : p ≤ h.length) : (cell h p).1 ≤ h.length ∧
    (cell h p).2 ≤ h.length ∧ tree h (cell h p).1 = (tree h p).hd ∧ tree h (cell h p).2 = (tree h p).tl := by
  obtain rfl | pos := p.eq_zero_or_pos
  · simp [cell]
  · obtain ⟨left, right, join⟩ := ordered.tree_cell pos hp
    exact ⟨left.le.trans hp, right.le.trans hp, join ▸ rfl, join ▸ rfl⟩

/-- If no cell occurs twice, a tree has one pointer only. -/
theorem Ordered.tree_inj (ordered : Ordered h) (once : h.Nodup) (hp : p ≤ h.length) (hq : q ≤ h.length)
    (e : tree h p = tree h q) : p = q := by
  induction p using Nat.strong_induction_on generalizing q with | _ p ih => ?_
  obtain rfl | pos := p.eq_zero_or_pos
  · exact ((tree_eq_nil hq).1 (e.symm.trans tree_zero)).symm
  have pos' : 0 < q := Nat.pos_of_ne_zero fun z => pos.ne' ((tree_eq_nil hp).1 (e.trans (z ▸ tree_zero)))
  obtain ⟨l, r, join⟩ := ordered.tree_cell pos hp
  obtain ⟨l', r', join'⟩ := ordered.tree_cell pos' hq
  rw [join, join', cons.injEq] at e
  have same : cell h p = cell h q := Prod.ext (ih _ l (by omega) (by omega) e.1) (ih _ r (by omega) (by omega) e.2)
  rw [cell, cell, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega),
    once.getElem_inj_iff] at same
  omega

end Heap

open Heap

/-- A heap and a pointer. -/
abbrev Packed : Type := Heap × ℕ

namespace Packed

variable {n N : ℕ} {z : Packed}

/-- The pointers are valid, and there are at most `N` cells. -/
@[expose] def Fits (N : ℕ) (z : Packed) : Prop := Ordered z.1 ∧ z.2 ≤ z.1.length ∧ z.1.length ≤ N

/-- The tree at the pointer. -/
@[expose] def val (z : Packed) : BinaryTree := tree z.1 z.2

theorem Fits.mono (fits : z.Fits n) (le : n ≤ N) : z.Fits N := ⟨fits.1, fits.2.1, fits.2.2.trans le⟩

theorem Fits.tight (fits : z.Fits n) : z.Fits z.1.length := ⟨fits.1, fits.2.1, le_rfl⟩

end Packed

end QL
