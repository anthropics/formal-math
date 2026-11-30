/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Size.Basic
public import Mathlib.Data.List.SplitLengths
import QL.Comb.List.Basic

/-! # The sizes of lists -/

public section

namespace QL

open QL.BinaryTree

variable {α β : Type} [Enc α] [Enc β] {u v : List α} {k : ℕ}

theorem leafCount_cons (a : α) (l : List α) : leafCount (a :: l) = leafCount a + leafCount l := rfl

theorem leafCount_list (l : List α) : leafCount l = (l.map leafCount).sum + 1 :=
  (size_list _).trans (by rw [List.map_map]; rfl)

theorem length_lt_leafCount (l : List α) : l.length < leafCount l :=
  (List.length_map enc).ge.trans_lt (length_lt_size _)

theorem leafCount_append (l l' : List α) : leafCount (l ++ l') + 1 = leafCount l + leafCount l' := by
  simp [leafCount_list]
  omega

theorem leafCount_append_le (u v : List α) : leafCount (u ++ v) ≤ leafCount u + leafCount v :=
  (Nat.le_succ _).trans_eq (leafCount_append u v)

theorem leafCount_concat (l : List α) (a : α) : leafCount (l ++ [a]) = leafCount l + leafCount a := by
  have := leafCount_append l [a]
  have : leafCount [a] = leafCount a + 1 := rfl
  omega

theorem leafCount_perm (h : u.Perm v) : leafCount u = leafCount v := by simp [leafCount_list, (h.map _).sum_nat]

/-! ## Parts -/

theorem leafCount_le_of_mem {a : α} {l : List α} (h : a ∈ l) : leafCount a ≤ leafCount l :=
  size_le_list (List.mem_map_of_mem h)

theorem leafCount_le_of_sublist (h : u.Sublist v) : leafCount u ≤ leafCount v := by
  induction h <;> simp [leafCount] at * <;> omega

theorem leafCount_le_of_suffix (h : u <:+ v) : leafCount u ≤ leafCount v := leafCount_le_of_sublist h.sublist

theorem leafCount_tail_le (l : List α) : leafCount l.tail ≤ leafCount l := leafCount_le_of_sublist l.tail_sublist

theorem leafCount_getD_le {l : List α} {n : ℕ} {z : α} (h : l.getD n z ≠ z) :
    leafCount (l.getD n z) ≤ leafCount l :=
  leafCount_le_of_mem ((List.mem_cons.1 (l.getD_mem_cons n z)).resolve_left h)

theorem leafCount_head?_add_tail_le (l : List α) : leafCount l.head? + leafCount l.tail ≤ leafCount l + 2 := by
  cases l <;> simp [leafCount]
  omega

theorem leafCount_head?_le (l : List α) : leafCount l.head? ≤ leafCount l + 1 := by
  cases l with
  | nil => simp [leafCount]
  | cons a l =>
    have := (enc l).size_pos
    simp [leafCount]
    omega

/-- The pieces are disjoint parts of the list. -/
theorem leafCount_splitLengths_le (ns : List ℕ) (l : List α) :
    leafCount (ns.splitLengths l) ≤ leafCount l + ns.length := by
  induction ns generalizing l with
  | nil => exact (enc l).size_pos.trans_le (Nat.le_add_right ..)
  | cons n ns ih =>
    have parts := leafCount_append (l.take n) (l.drop n)
    have rest := ih (l.drop n)
    simp only [List.take_append_drop, List.splitLengths_cons, leafCount, enc_cons, BinaryTree.size,
      List.length_cons] at *
    omega

/-! ## Short members -/

theorem leafCount_le_mul (h : ∀ x ∈ u, leafCount x ≤ k) : leafCount u ≤ u.length * k + 1 := by
  induction u <;> simp_all [leafCount, add_mul]
  omega

theorem leafCount_bits_le (l : List Bool) : leafCount l ≤ 2 * l.length + 1 :=
  (leafCount_le_mul fun b _ => leafCount_bool_le b).trans_eq (by rw [mul_comm])

@[simp] theorem leafCount_unary (n : ℕ) : leafCount (unary n) = n + 1 :=
  (congrArg size (enc_unary n)).trans (size_ofUnary n)

/-! ## Lists made from lists -/

theorem leafCount_set_le (l : List α) (u : ℕ) {x z : α} {c : ℕ}
    (h : leafCount x ≤ leafCount (l.getD u z) + c) : leafCount (l.set u x) ≤ leafCount l + c := by
  induction l generalizing u with
  | nil => exact Nat.le_add_right ..
  | cons y l ih =>
    cases u <;> simp only [List.set_cons_zero, List.set_cons_succ, leafCount_cons]
    · exact (Nat.add_le_add_right h _).trans_eq (Nat.add_right_comm ..)
    · exact (Nat.add_le_add_left (ih _ h) _).trans_eq (Nat.add_assoc ..).symm

theorem leafCount_map_le_mul {α β γ : Type} [Enc β] [Enc γ] {f : α → β} {g : α → γ} {k : ℕ} (hk : 1 ≤ k)
    {l : List α} (h : ∀ x ∈ l, leafCount (f x) ≤ leafCount (g x) * k) :
    leafCount (l.map f) ≤ leafCount (l.map g) * k := by
  induction l with
  | nil => simpa [leafCount] using hk
  | cons x l ih =>
    have := add_le_add (h x (.head _)) (ih fun y hy => h y (.tail _ hy))
    rwa [← add_mul] at this

theorem leafCount_map_le {f : α → β} {l : List α} (h : ∀ x, leafCount (f x) ≤ leafCount x) :
    leafCount (l.map f) ≤ leafCount l := by
  rw [leafCount_list, leafCount_list, List.map_map]; exact Nat.succ_le_succ (List.sum_le_sum fun x _ => h x)

theorem leafCount_flatten_le (u : List (List α)) : leafCount u.flatten ≤ leafCount u := by
  induction u with
  | nil => rfl
  | cons x u ih =>
    have append := leafCount_append x u.flatten
    simp [leafCount] at *
    omega

theorem leafCount_flatMap_le {g : α → List β} (h : ∀ a, leafCount (g a) ≤ leafCount a) (l : List α) :
    leafCount (l.flatMap g) ≤ leafCount l := (leafCount_flatten_le (l.map g)).trans (leafCount_map_le h)

theorem leafCount_zip_le (u : List α) (v : List β) : leafCount (u.zip v) ≤ leafCount u + leafCount v := by
  induction u generalizing v with
  | nil => exact Nat.le_add_right ..
  | cons x u ih =>
    cases v with
    | nil => exact Nat.le_add_left ..
    | cons y v =>
      have := ih v
      simp [leafCount] at *
      omega

theorem leafCount_product_le (u : List α) (v : List β) :
    leafCount (u ×ˢ v) ≤ v.length * leafCount u + u.length * leafCount v + 1 := by
  induction u with
  | nil => simp [leafCount]
  | cons a u ih =>
    have row_le : leafCount (v.map (a, ·)) ≤ v.length * leafCount a + leafCount v := by
      clear ih
      induction v <;> simp [leafCount, add_mul] at *
      omega
    have := leafCount_append (v.map (a, ·)) (u ×ˢ v)
    simp [leafCount, add_mul, mul_add] at *
    omega

end QL
