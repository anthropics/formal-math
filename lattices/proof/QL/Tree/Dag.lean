/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Finset.Card
public import QL.Tree.Ex

/-! # The space that a tree takes when equal subtrees are stored once -/

public section

namespace QL

namespace BinaryTree

/-- The subtrees. -/
@[expose] def subs : BinaryTree → Finset BinaryTree
  | nil => {nil}
  | a ⫶ b => insert (a ⫶ b) (a.subs ∪ b.subs)

/-- The number of distinct subtrees. -/
@[expose] def dag (v : BinaryTree) : ℕ := v.subs.card

/-- At most `n` subtrees of `v` are not subtrees of `A`. -/
@[expose] def New (A v : BinaryTree) (n : ℕ) : Prop := (v.subs \ A.subs).card ≤ n

variable {A B a b c k v w : BinaryTree} {m n : ℕ}

@[simp] theorem nil_mem_subs (v : BinaryTree) : nil ∈ v.subs := by induction v <;> simp [subs, *]
@[simp] theorem self_mem_subs (v : BinaryTree) : v ∈ v.subs := by cases v <;> simp [subs]
theorem mem_subs_cons : w ∈ (a ⫶ b).subs ↔ w = a ⫶ b ∨ w ∈ a.subs ∨ w ∈ b.subs := by simp [subs]
theorem mem_left (h : w ∈ a.subs) : w ∈ (a ⫶ b).subs := mem_subs_cons.2 (.inr (.inl h))
theorem mem_right (h : w ∈ b.subs) : w ∈ (a ⫶ b).subs := mem_subs_cons.2 (.inr (.inr h))

theorem subs_subset (h : w ∈ v.subs) : w.subs ⊆ v.subs := by
  induction v with
  | nil => rw [Finset.mem_singleton.1 h]
  | cons a b ih ih' =>
    obtain rfl | h | h := mem_subs_cons.1 h
    exacts [fun _ e => e, fun _ e => mem_left (ih h e), fun _ e => mem_right (ih' h e)]

theorem hd_mem (h : w ∈ v.subs) : w.hd ∈ v.subs := subs_subset h (by cases w; exacts [by simp, mem_left (by simp)])
theorem tl_mem (h : w ∈ v.subs) : w.tl ∈ v.subs := subs_subset h (by cases w; exacts [by simp, mem_right (by simp)])

namespace New

theorem mono (h : New A v m) (e : m ≤ n) : New A v n := h.trans e
theorem mem (h : v ∈ A.subs) : New A v 0 := by simp [New, subs_subset h]
theorem refl : New A A 0 := mem (by simp)

theorem cons (h : New A a m) (h' : New A b n) : New A (a ⫶ b) (m + n + 1) := by
  refine (Finset.card_le_card (t := insert (a ⫶ b) (a.subs \ A.subs ∪ b.subs \ A.subs)) fun w => ?_).trans
    ((Finset.card_insert_le ..).trans (Nat.succ_le_succ ((Finset.card_union_le ..).trans (Nat.add_le_add h h'))))
  simp only [Finset.mem_sdiff, mem_subs_cons, Finset.mem_insert, Finset.mem_union]; tauto

theorem trans (h : New A B m) (h' : New B v n) : New A v (m + n) := by
  refine (Finset.card_le_card (t := B.subs \ A.subs ∪ v.subs \ B.subs) fun w => ?_).trans
    ((Finset.card_union_le ..).trans (Nat.add_le_add h h'))
  simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

/-- Relative to a tree that contains `A`. -/
theorem up (h : New A v m) (e : A ∈ B.subs) : New B v m := ((mem e).trans h).mono (by omega)

theorem size (A v : BinaryTree) : New A v v.size := by
  suffices New A v (v.size - 1) from this.mono (by omega)
  induction v with
  | nil => exact mem (by simp)
  | cons a b ih ih' => exact (ih.cons ih').mono (by have := a.size_pos; have := b.size_pos; simp; omega)

theorem dag_le (h : New A v n) : v.dag ≤ A.dag + n :=
  (Finset.card_le_card_sdiff_add_card (t := A.subs)).trans ((Nat.add_le_add_right h _).trans_eq (Nat.add_comm ..))

/-- An expression takes trees apart and makes at most `e.rows` new ones. -/
theorem eval (e : TreeEx) (v : BinaryTree) : New v (e.eval v) e.rows := by
  induction e with
  | self => exact refl
  | nil => exact mem (nil_mem_subs _)
  | hd e ih => exact ih.trans (mem (hd_mem (self_mem_subs _)))
  | tl e ih => exact ih.trans (mem (tl_mem (self_mem_subs _)))
  | cons a b iha ihb => exact iha.cons ihb
  | ifNil t a b _ iha ihb =>
    rw [TreeEx.eval, TreeEx.rows]
    split
    · exact iha.mono (by omega)
    · exact ihb.mono (by omega)

/-- A step builds its value and its stack from parts of the configuration. -/
theorem step (v c k : BinaryTree) : New (v ⫶ c ⫶ k) ((BinaryTree.next v c k).1 ⫶ (BinaryTree.next v c k).2) 14 :=
  eval_stepEx v (c ⫶ k) ▸ rows_stepEx ▸ eval stepEx _

/-- A program has returned `a`. -/
theorem ret (h : New (v ⫶ c ⫶ k) a n) : New (v ⫶ c ⫶ k) (a ⫶ k) (n + 1) :=
  h.cons (mem (mem_right (mem_right (by simp))))

end New

theorem dag_le_size (v : BinaryTree) : v.dag ≤ v.size + 1 := (New.size nil v).dag_le.trans_eq (Nat.add_comm ..)

end BinaryTree

theorem StepsIf.new {ok t v k w l} (h : StepsIf ok t v k w l) : BinaryTree.New (v ⫶ k) (w ⫶ l) (14 * t) := by
  induction h with
  | refl => exact BinaryTree.New.refl.mono (by omega)
  | step _ _ _ ih => exact ((BinaryTree.New.step ..).trans ih).mono (by omega)

/-- The result of a program is made of parts of the input and of the program, and of new cells. -/
theorem Eval.new {c x y t} (h : Eval c x y t) : BinaryTree.New x y (c.size + 14 * t + 2) :=
  open BinaryTree in
  ((((New.refl.cons ((New.size x c).cons (.mem (nil_mem_subs x)))).trans (h nil).new).trans
    (.mem (mem_left (self_mem_subs _))))).mono (by omega)

end QL
