/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Tree
public import QL.Tactic.Small

/-! # Binary trees: subtrees, size, numbers in unary, lists and bit strings -/

public section

namespace QL.BinaryTree

/-- The length of the right spine. -/
@[expose] def un : BinaryTree → ℕ
  | nil => 0
  | _ ⫶ b => b.un + 1

@[simp] theorem size_nil : nil.size = 1 := rfl
@[simp] theorem size_cons (a b : BinaryTree) : (a ⫶ b).size = a.size + b.size := rfl
@[simp] theorem hd_nil : nil.hd = nil := rfl
@[simp] theorem hd_cons (a b : BinaryTree) : (a ⫶ b).hd = a := rfl
@[simp] theorem tl_nil : nil.tl = nil := rfl
@[simp] theorem tl_cons (a b : BinaryTree) : (a ⫶ b).tl = b := rfl
theorem ofUnary_zero : ofUnary 0 = nil := rfl
theorem ofUnary_succ (n : ℕ) : ofUnary (n + 1) = nil ⫶ ofUnary n := rfl
@[simp] theorem un_ofUnary (n : ℕ) : (ofUnary n).un = n := by induction n <;> simp [ofUnary_zero, ofUnary_succ, un, *]
@[simp] theorem size_ofUnary (n : ℕ) : (ofUnary n).size = n + 1 := by
  induction n <;> simp [ofUnary_zero, ofUnary_succ, *]; omega

theorem cons_ne_nil {a b : BinaryTree} (h : a ⫶ b = nil) : False := nomatch h

theorem size_pos (t : BinaryTree) : 0 < t.size := by induction t <;> simp; omega
theorem size_hd (t : BinaryTree) : t.hd.size ≤ t.size := by cases t <;> simp
theorem size_tl (t : BinaryTree) : t.tl.size ≤ t.size := by cases t <;> simp

theorem ofUnary_injective : ofUnary.Injective := Function.LeftInverse.injective un_ofUnary

theorem iterate_tl_eq_nil (n : ℕ) (v : BinaryTree) : tl^[n] v = nil ↔ v.un ≤ n := by
  induction n generalizing v with
  | zero => cases v <;> simp [un]
  | succ n ih => rw [Function.iterate_succ_apply, ih]; cases v <;> simp [un]

/-! ## Lists of trees -/

@[simp] theorem list_nil : list [] = nil := rfl

@[simp] theorem list_cons (a : BinaryTree) (l : List BinaryTree) : list (a :: l) = a ⫶ list l := rfl

/-- The members of a list. -/
@[expose] def items : BinaryTree → List BinaryTree
  | nil => []
  | a ⫶ t => a :: t.items

@[simp] theorem items_list (l : List BinaryTree) : (list l).items = l := by induction l <;> simp [items, *]

theorem list_injective : list.Injective := Function.LeftInverse.injective items_list

theorem size_list (l : List BinaryTree) : (list l).size = (l.map size).sum + 1 := by
  induction l <;> simp [*]
  omega

theorem length_lt_size (l : List BinaryTree) : l.length < (list l).size := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have head_pos : 0 < a.size := a.size_pos
    rw [list_cons, size_cons, List.length_cons]
    omega

theorem size_le_list {a : BinaryTree} {l : List BinaryTree} (h : a ∈ l) : a.size ≤ (list l).size := by
  induction h <;> rw [list_cons, size_cons] <;> omega

/-! ## Bit strings -/

/-- A bit string as a tree. -/
@[expose] def bits (l : List Bool) : BinaryTree := list (l.map bit)

/-- The bit string that a tree spells. -/
@[expose] def unbits : BinaryTree → List Bool
  | nil => []
  | a ⫶ t => decide (a ≠ nil) :: t.unbits

@[simp] theorem bits_nil : bits [] = nil := rfl

@[simp] theorem bits_cons (b : Bool) (l : List Bool) : bits (b :: l) = bit b ⫶ bits l := rfl

@[simp] theorem unbits_bits (l : List Bool) : (bits l).unbits = l := by
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [unbits, bit, ih]

theorem getD_unbits (v : BinaryTree) (j : ℕ) : v.unbits.getD j false = decide ((tl^[j] v).hd ≠ nil) := by
  induction j generalizing v with
  | zero => cases v <;> rfl
  | succ j ih =>
    cases v
    · exact ih nil
    · exact ih _

end QL.BinaryTree
