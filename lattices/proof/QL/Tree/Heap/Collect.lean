/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Heap.Eval
public import QL.Tree.Dag
import Mathlib.Data.List.GetD

/-! # The collection leaves one cell for each subtree -/

public section

namespace QL.Packed

open QL.BinaryTree Heap

variable {h : Heap} {M : List ℕ} {N : ℕ} {z : Packed} {v : BinaryTree}

/-- First pass, from the newest cell `s.1` down: the cells to which a marked cell points are marked. -/
@[expose] def mark (s : ℕ × List ℕ) (x : ℕ × ℕ) : ℕ × List ℕ := (s.1 - 1, if s.1 ∈ s.2 then x.1 :: x.2 :: s.2 else s.2)

/-- The new place of the cell `p`; `f` lists the places, that of the newest cell first. -/
@[expose] def moved (f : List ℕ) (p : ℕ) : ℕ := f.getD (f.length - p) 0

/-- Second pass, from the oldest cell up: a marked cell is copied, unless an equal cell is there. -/
@[expose] def copy (M : List ℕ) (x : ℕ × ℕ) (w : Heap × List ℕ) : Heap × List ℕ :=
  if w.2.length + 1 ∈ M then
    if (moved w.2 x.1, moved w.2 x.2) ∈ w.1 then (w.1, (w.1.length - w.1.idxOf (moved w.2 x.1, moved w.2 x.2)) :: w.2)
    else ((moved w.2 x.1, moved w.2 x.2) :: w.1, (w.1.length + 1) :: w.2)
  else (w.1, 0 :: w.2)

/-- The marked cells. -/
@[expose] def marks (z : Packed) : List ℕ := (z.1.foldl mark (z.1.length, [z.2])).2

/-- One cell is left for each subtree of the tree at the pointer. -/
@[expose] def collect (z : Packed) : Packed := (z.1.foldr (copy z.marks) ([], [])).map id (moved · z.2)

/-- Marked cells point to marked cells. -/
private def Closed (M : List ℕ) : Heap → Prop
  | [] => True
  | x :: h => (top h ∈ M → x.1 ∈ M ∧ x.2 ∈ M) ∧ Closed M h

private theorem foldl_mark (ordered : Ordered h) (M : List ℕ) {M'} (e : (h.foldl mark (h.length, M)).2 = M') :
    M ⊆ M' ∧ Closed M' h ∧ ∀ p ∈ M', p ∈ M ∨ p < h.length ∧ ∃ q ∈ M, q ≤ h.length ∧ tree h p ∈ (tree h q).subs := by
  induction h generalizing M with
  | nil => exact e ▸ ⟨List.Subset.refl _, trivial, fun _ => .inl⟩
  | cons x h ih =>
    obtain ⟨left, right, ordered⟩ := ordered
    by_cases marked : top h ∈ M
    · obtain ⟨more, closed, below⟩ := ih ordered (x.1 :: x.2 :: M) (by simpa [mark, show _ + 1 ∈ M from marked] using e)
      refine ⟨fun p hp => more (by simp [hp]), ⟨fun _ => ⟨more (by simp), more (by simp)⟩, closed⟩, fun p hp => ?_⟩
      have child {c} (hc : c = x.1 ∨ c = x.2) (le : p ≤ h.length) (sub : tree h p ∈ (tree h c).subs) :
          p < (x :: h).length ∧ ∃ q ∈ M, q ≤ (x :: h).length ∧ tree (x :: h) p ∈ (tree (x :: h) q).subs := by
        refine ⟨Nat.lt_succ_of_le le, _, marked, le_rfl, ?_⟩
        rw [tree_top, tree_cons le]
        obtain rfl | rfl := hc
        exacts [mem_left sub, mem_right sub]
      obtain mem | ⟨lt, q, mem, le, sub⟩ := below p hp <;> simp only [List.mem_cons] at mem
      · obtain rfl | rfl | mem := mem
        exacts [.inr (child (.inl rfl) left (by simp)), .inr (child (.inr rfl) right (by simp)), .inl mem]
      · obtain mem | mem := or_assoc.2 mem
        · exact .inr (child mem lt.le sub)
        · exact .inr ⟨lt.trans (by simp), q, mem, le.trans (by simp), by rwa [tree_cons lt.le, tree_cons le]⟩
    · obtain ⟨more, closed, below⟩ := ih ordered M (by simpa [mark, show _ + 1 ∉ M from marked] using e)
      refine ⟨more, ⟨fun new => ((below _ new).elim marked fun h => by simp [top] at h).elim, closed⟩, fun p hp => ?_⟩
      exact (below p hp).imp_right fun ⟨lt, q, mem, le, sub⟩ =>
        ⟨lt.trans (by simp), q, mem, le.trans (by simp), by rwa [tree_cons lt.le, tree_cons le]⟩

/-- The cells of `h` have been copied to `w.1`. -/
private structure Copied (M : List ℕ) (v : BinaryTree) (h : Heap) (w : Heap × List ℕ) : Prop where
  places : w.2.length = h.length
  fewer : w.1.length ≤ h.length
  ordered : Ordered w.1
  once : w.1.Nodup
  same : ∀ p ≤ h.length, p = 0 ∨ p ∈ M → moved w.2 p ≤ w.1.length ∧ tree w.1 (moved w.2 p) = tree h p
  live : ∀ q ≤ w.1.length, tree w.1 q ∈ v.subs

private theorem foldr_copy (ordered : Ordered h) (closed : Closed M h)
    (live : ∀ p ∈ M, p ≤ h.length → tree h p ∈ v.subs) : Copied M v h (h.foldr (copy M) ([], [])) := by
  induction h with
  | nil => exact ⟨rfl, le_rfl, trivial, .nil, by simp [moved, tree], by simp [tree]⟩
  | cons x h ih =>
    have H := ih ordered.2.2 closed.2 fun p mem le => tree_cons le ▸ live p mem (le.trans (by simp))
    rw [List.foldr_cons]
    generalize h.foldr (copy M) ([], []) = w at H
    have same {N : Heap} {y} (ext : w.1 <:+ N) (new : top h ∈ M → y ≤ N.length ∧ tree N y = tree (x :: h) (top h)) p
        (hp : p ≤ top h) (mem : p = 0 ∨ p ∈ M) :
        moved (y :: w.2) p ≤ N.length ∧ tree N (moved (y :: w.2) p) = tree (x :: h) p := by
      obtain rfl | lt := hp.eq_or_lt
      · simpa [moved, H.places, top] using new (mem.resolve_left (Nat.succ_ne_zero _))
      · have le : p ≤ h.length := Nat.le_of_lt_succ lt
        obtain ⟨g, rfl⟩ := ext
        have old : moved (y :: w.2) p = moved w.2 p := by simp [moved, H.places, Nat.succ_sub le]
        rw [old, tree_append (H.same p le mem).1, tree_cons le]
        exact ⟨(H.same p le mem).1.trans (by simp), (H.same p le mem).2⟩
    have fewer := H.fewer.trans (Nat.le_succ _)
    rw [copy, H.places]
    split_ifs with marked known
    rotate_right
    · exact { H with places := congrArg (· + 1) H.places, fewer, same := same List.suffix_rfl (absurd · marked) }
    all_goals
      obtain ⟨l, left⟩ := H.same x.1 ordered.1 (.inr (closed.1 marked).1)
      obtain ⟨r, right⟩ := H.same x.2 ordered.2.1 (.inr (closed.1 marked).2)
    · have found := List.idxOf_lt_length_iff.2 known
      refine { H with places := congrArg (· + 1) H.places, fewer, same := same List.suffix_rfl fun _ => ⟨by simp, ?_⟩ }
      rw [(H.ordered.tree_cell (by omega) (by simp)).2.2, cell, Nat.sub_sub_self found.le,
        List.getD_eq_getElem _ _ found, List.getElem_idxOf, left, right, tree_top]
    · have new : tree ((moved w.2 x.1, moved w.2 x.2) :: w.1) (top w.1) = tree (x :: h) (top h) := by
        rw [tree_top, tree_top, left, right]
      refine ⟨congrArg (· + 1) H.places, Nat.succ_le_succ H.fewer, ⟨l, r, H.ordered⟩, List.nodup_cons.2 ⟨known, H.once⟩,
        same (List.suffix_cons ..) fun _ => ⟨le_rfl, new⟩, fun q hq => ?_⟩
      obtain rfl | lt := (show q ≤ top w.1 from hq).eq_or_lt
      · exact new ▸ live _ marked le_rfl
      · exact tree_cons (Nat.le_of_lt_succ lt) ▸ H.live q (Nat.le_of_lt_succ lt)

/-- The tree stays, and the cells are at most as many as before and as its distinct subtrees. -/
theorem Fits.collect (fits : z.Fits N) : z.collect.Fits (min N z.val.dag) ∧ z.collect.val = z.val := by
  obtain ⟨more, closed, below⟩ := foldl_mark fits.1 [z.2] (M' := z.marks) rfl
  have H := foldr_copy (v := z.val) fits.1 closed fun p mem _ => by
    obtain root | ⟨-, q, root, -, sub⟩ := below p mem <;> rw [List.mem_singleton] at root <;> simp_all [val]
  obtain ⟨le, same⟩ := H.same z.2 fits.2.1 (.inr (more (by simp)))
  refine ⟨⟨H.ordered, le, le_min (H.fewer.trans fits.2.2) (Nat.le_of_succ_le ?_)⟩, same⟩
  exact (Finset.card_range _).ge.trans (Finset.card_le_card_of_injOn _
    (fun q hq => H.live q (Nat.le_of_lt_succ (Finset.mem_range.1 hq)))
    fun p hp q hq => H.ordered.tree_inj H.once (Nat.le_of_lt_succ (Finset.mem_range.1 hp))
      (Nat.le_of_lt_succ (Finset.mem_range.1 hq)))

/-- What the passes of the collection hold is bounded by the number of cells. -/
theorem Fits.marking (fits : z.Fits N) {u : Heap} (pre : u <+: z.1) {s} (e : u.foldl mark (z.1.length, [z.2]) = s) :
    s.1 ≤ N ∧ s.2.length ≤ 2 * u.length + 1 ∧ ∀ p ∈ s.2, p ≤ N := by
  induction u using List.reverseRecOn generalizing s with
  | nil => simpa [← e] using ⟨fits.2.2, fits.2.1.trans fits.2.2⟩
  | append_singleton u x ih =>
    obtain ⟨at_, few, low⟩ := ih ((List.prefix_append ..).trans pre) rfl
    have := fits.1.le x (pre.subset (by simp))
    have := fits.2.2
    rw [← e, List.foldl_concat, mark]
    split <;> simp only [List.length_append, List.length_cons, List.forall_mem_cons]
    · exact ⟨by omega, by simp; omega, by omega, by omega, low⟩
    · exact ⟨by omega, by omega, low⟩

theorem copying (M : List ℕ) (u : Heap) {w} (e : u.foldr (copy M) ([], []) = w) : w.1.length ≤ u.length ∧
    (∀ x ∈ w.1, x.1 ≤ u.length ∧ x.2 ≤ u.length) ∧ w.2.length = u.length ∧ ∀ p ∈ w.2, p ≤ u.length := by
  induction u generalizing w with
  | nil => simp [← e]
  | cons x u ih =>
    obtain ⟨few, cells, places, low⟩ := ih rfl
    have old p := Nat.le_succ_of_le (List.getD_of_forall low (Nat.zero_le _) p)
    replace cells x hx := (cells x hx).imp Nat.le_succ_of_le Nat.le_succ_of_le
    replace low p hp := Nat.le_succ_of_le (low p hp)
    rw [← e, List.foldr_cons, copy]
    split_ifs <;> simp only [List.length_cons, List.forall_mem_cons]
    exacts [⟨by omega, cells, by omega, by omega, low⟩, ⟨by omega, ⟨⟨old _, old _⟩, cells⟩, by omega, by omega, low⟩,
      ⟨by omega, cells, by omega, by omega, low⟩]

/-- The operations, and then the collection. -/
@[expose] def step (z : Packed) (l : List Op) : Packed := (run l z).collect

/-- The heap holds `v` in no more cells than `v` has distinct subtrees, and in at most `N`. -/
structure Holds (z : Packed) (N : ℕ) (v : BinaryTree) : Prop where
  fits : z.Fits N
  val : z.val = v
  length_le : z.1.length ≤ v.dag

theorem holds_nil (N : ℕ) : Holds ([], 0) N nil := ⟨⟨trivial, le_rfl, N.zero_le⟩, rfl, Nat.zero_le _⟩

theorem Holds.step (h : z.Holds N v) (e : TreeEx) (room : z.1.length + e.ops.length ≤ N) :
    (z.step e.ops).Holds N (e.eval v) := by
  obtain ⟨fits, same⟩ := (h.fits.tight.run e.ops).collect
  rw [h.fits.val_run, h.val] at fits same
  exact ⟨fits.mono ((min_le_left ..).trans room), same, fits.2.2.trans (min_le_right ..)⟩

end QL.Packed
