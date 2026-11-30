/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Heap.Basic
public import QL.Tree.Ex
public import QL.Tree.Prefix
public import QL.Comb.List.Basic

/-! # Expressions are evaluated on pointers -/

public section

namespace QL

open QL.BinaryTree Heap

/-- The operations on a stack of pointers. -/
inductive Heap.Op : Type
  | given | leaf | hd | tl | join | choose
  deriving DecidableEq

/-- An expression in postfix order. -/
@[expose] def TreeEx.ops : TreeEx → List Op
  | self => [.given]
  | nil => [.leaf]
  | hd e => e.ops ++ [.hd]
  | tl e => e.ops ++ [.tl]
  | cons a b => b.ops ++ a.ops ++ [.join]
  | ifNil c a b => b.ops ++ a.ops ++ c.ops ++ [.choose]

theorem TreeEx.ops_quote (v : BinaryTree) :
    (TreeEx.quote v).ops = v.prefixCode.reverse.map fun b => if b = true then .join else .leaf := by
  induction v <;> simp [quote, ops, BinaryTree.prefixCode, *]

theorem TreeEx.length_ops_quote (v : BinaryTree) : (TreeEx.quote v).ops.length + 1 = 2 * v.size := by
  simpa [ops_quote] using v.length_prefixCode

namespace Packed

variable {h : Heap} {s n N : ℕ} {z : Packed} {w : Heap × List ℕ}

/-- One operation on a heap and a stack of pointers; `s` points to the given tree. -/
@[expose] def act (s : ℕ) (w : Heap × List ℕ) : Op → Heap × List ℕ
  | .given => (w.1, s :: w.2)
  | .leaf => (w.1, 0 :: w.2)
  | .hd => (w.1, (cell w.1 (w.2.getD 0 0)).1 :: w.2.drop 1)
  | .tl => (w.1, (cell w.1 (w.2.getD 0 0)).2 :: w.2.drop 1)
  | .join => ((w.2.getD 0 0, w.2.getD 1 0) :: w.1, (w.1.length + 1) :: w.2.drop 2)
  | .choose => (w.1, w.2.getD (if w.2.getD 0 0 = 0 then 1 else 2) 0 :: w.2.drop 3)

/-- The operations `l` are applied to the tree at the pointer. -/
@[expose] def run (l : List Op) (z : Packed) : Packed := ((l.foldl (act z.2) (z.1, [])).map id (·.getD 0 0))

/-- After `n` operations on a heap of `N` cells. -/
structure Reached (s N n : ℕ) (w : Heap × List ℕ) : Prop where
  ordered : Ordered w.1
  given : s ≤ w.1.length
  stack : ∀ p ∈ w.2, p ≤ w.1.length
  cells : w.1.length ≤ N + n
  height : w.2.length ≤ n

theorem Reached.getD (h : Reached s N n w) (i : ℕ) : w.2.getD i 0 ≤ w.1.length :=
  List.getD_of_forall h.stack (Nat.zero_le _) i

theorem Reached.act (h : Reached s N n w) (c : Op) : Reached s N (n + 1) (act s w c) := by
  have top := cell_spec h.ordered (h.getD 0)
  have push {p k} (hp : p ≤ w.1.length) : Reached s N (n + 1) (w.1, p :: w.2.drop k) :=
    ⟨h.ordered, h.given, List.forall_mem_cons.2 ⟨hp, fun q hq => h.stack q (List.mem_of_mem_drop hq)⟩,
      Nat.le_succ_of_le h.cells, by have := h.height; simp; omega⟩
  cases c
  · exact push (k := 0) h.given
  · exact push (k := 0) (Nat.zero_le _)
  · exact push top.1
  · exact push top.2.1
  · exact ⟨⟨h.getD 0, h.getD 1, h.ordered⟩, Nat.le_succ_of_le h.given, List.forall_mem_cons.2
      ⟨le_rfl, fun q hq => Nat.le_succ_of_le (h.stack q (List.mem_of_mem_drop hq))⟩, Nat.succ_le_succ h.cells,
      by have := h.height; simp [Packed.act]; omega⟩
  · exact push (h.getD _)

theorem Reached.foldl (h : Reached s N n w) (l : List Op) :
    Reached s N (n + l.length) (l.foldl (Packed.act s) w) := by
  induction l generalizing n w with
  | nil => exact h
  | cons c l ih => simpa [add_assoc, add_comm 1] using ih (h.act c)

theorem Fits.reached (fits : z.Fits N) : Reached z.2 N 0 (z.1, []) :=
  ⟨fits.1, fits.2.1, nofun, fits.2.2, le_rfl⟩

theorem Fits.run (fits : z.Fits N) (l : List Op) : (run l z).Fits (N + l.length) :=
  have after := fits.reached.foldl l
  ⟨after.ordered, after.getD 0, after.cells.trans_eq (by rw [zero_add])⟩

/-- The value of an expression is put on the stack. -/
private theorem foldl_ops (e : TreeEx) (ordered : Ordered h) (hs : s ≤ h.length) (st : List ℕ) : ∃ g p,
    e.ops.foldl (act s) (h, st) = (g ++ h, p :: st) ∧ Ordered (g ++ h) ∧ p ≤ (g ++ h).length ∧
      tree (g ++ h) p = e.eval (tree h s) := by
  have grown {h : Heap} {p} (hp : p ≤ h.length) (g) : p ≤ (g ++ h).length := hp.trans (by simp)
  induction e generalizing h st with
  | self => exact ⟨[], s, rfl, ordered, hs, rfl⟩
  | nil => exact ⟨[], 0, rfl, ordered, Nat.zero_le _, (tree_eq_nil (Nat.zero_le _)).2 rfl⟩
  | hd e ih =>
    obtain ⟨g, p, run, ordered, hp, value⟩ := ih ordered hs st
    have top := cell_spec ordered hp
    exact ⟨g, _, by simp [TreeEx.ops, run, act], ordered, top.1, top.2.2.1.trans (congrArg hd value)⟩
  | tl e ih =>
    obtain ⟨g, p, run, ordered, hp, value⟩ := ih ordered hs st
    have top := cell_spec ordered hp
    exact ⟨g, _, by simp [TreeEx.ops, run, act], ordered, top.2.1, top.2.2.2.trans (congrArg tl value)⟩
  | cons a b iha ihb =>
    obtain ⟨g, q, run, ordered, hq, right⟩ := ihb ordered hs st
    obtain ⟨g', p, run', ordered, hp, left⟩ := iha ordered (grown hs g) (q :: st)
    refine ⟨(p, q) :: g' ++ g, (g' ++ (g ++ h)).length + 1, by simp [TreeEx.ops, run, run', act], ?_⟩
    rw [List.append_assoc, List.cons_append, tree, ite_eq_left rfl, left, tree_append hq, right, tree_append hs]
    exact ⟨⟨hp, grown hq g', ordered⟩, le_rfl, rfl⟩
  | ifNil c a b ihc iha ihb =>
    obtain ⟨g, q, run, ordered, hq, other⟩ := ihb ordered hs st
    obtain ⟨g', p, run', ordered, hp, first⟩ := iha ordered (grown hs g) (q :: st)
    obtain ⟨g'', t, run'', ordered, ht, test⟩ := ihc ordered (grown (grown hs g) g') (p :: q :: st)
    rw [tree_append (grown hs g), tree_append hs] at test
    refine ⟨g'' ++ g' ++ g, if t = 0 then p else q, ?_, ?_⟩
    · by_cases zero : t = 0 <;> simp [TreeEx.ops, run, run', run'', act, zero]
    simp only [List.append_assoc, TreeEx.eval, ← test, tree_eq_nil ht]
    split
    · exact ⟨ordered, grown hp _, by rw [tree_append hp, first, tree_append hs]⟩
    · exact ⟨ordered, grown (grown hq _) _, by rw [tree_append (grown hq _), tree_append hq, other]⟩

theorem Fits.val_run (fits : z.Fits N) (e : TreeEx) : (Packed.run e.ops z).val = e.eval z.val := by
  obtain ⟨g, p, run, -, -, value⟩ := foldl_ops e fits.1 fits.2.1 []
  simpa [val, Packed.run, run] using value

/-- The pointer tells whether an expression evaluates to the leaf. -/
theorem Fits.run_eq_zero (fits : z.Fits N) (e : TreeEx) : (Packed.run e.ops z).2 = 0 ↔ e.eval z.val = nil := by
  rw [← fits.val_run, val, tree_eq_nil (fits.run _).2.1]

end Packed

end QL
