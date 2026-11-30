/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Stack.Basic

/-! # The contents of the stacks -/

public section

namespace QL

open QL.BinaryTree

namespace Tape

variable {σ : St} {j k : ℕ} {l l' : List Sym} {s : Sym} {H H' : ℕ∞}

@[simp] theorem length_laid (l : List Bool) : (laid l).length = l.length := by simp [laid]
@[simp] theorem laid_nil : laid [] = [] := rfl
@[simp] theorem laid_append (l l' : List Bool) : laid (l ++ l') = laid l' ++ laid l := by simp [laid]
theorem laid_cons (b : Bool) (l : List Bool) : laid (b :: l) = laid l ++ [some b] := by simp [laid]
theorem length_seg (v : BinaryTree) : (seg v).length = 2 * v.size := by simp [seg, length_prefixCode]
theorem size_le_length_seg (v : BinaryTree) : v.size ≤ (seg v).length :=
  (Nat.le_mul_of_pos_left _ two_pos).trans (length_seg v).ge

namespace St

@[ext] theorem ext {σ σ' : St} (h : ∀ j, σ j = σ' j) : σ = σ' := funext h
@[simp] theorem put_self : σ.put j l j = l ++ σ j := Function.update_self ..
@[simp] theorem put_ne (h : k ≠ j) : σ.put j l k = σ k := Function.update_of_ne h ..
theorem put_apply : σ.put j l k = if k = j then l ++ σ k else σ k := by split <;> simp [*]
@[simp] theorem put_put : (σ.put j l).put j l' = σ.put j (l' ++ l) := by
  ext k : 1
  simp only [put_apply]
  split <;> simp
theorem put_comm (h : j ≠ k) : (σ.put j l).put k l' = (σ.put k l').put j l := by
  ext i : 1
  simp only [put_apply]
  split <;> split <;> simp_all
@[simp] theorem top_put : (σ.put j (s :: l)).top j = s := by simp [top]
@[simp] theorem pop_self : σ.pop j j = (σ j).tail := Function.update_self ..
@[simp] theorem pop_ne (h : k ≠ j) : σ.pop j k = σ k := Function.update_of_ne h ..
theorem pop_apply : σ.pop j k = if k = j then (σ k).tail else σ k := by split <;> simp [*]
@[simp] theorem pop_put : (σ.put j (s :: l)).pop j = σ.put j l := by
  ext k : 1
  simp only [put_apply, pop_apply]
  split <;> simp

/-- The stacks without the top `n` symbols of the stack `j`. -/
@[expose] def cut (σ : St) (j n : ℕ) : St := Function.update σ j ((σ j).drop n)

@[simp] theorem cut_self {n} : σ.cut j n j = (σ j).drop n := Function.update_self ..
@[simp] theorem cut_ne {n} (h : k ≠ j) : σ.cut j n k = σ k := Function.update_of_ne h ..

theorem put_cut (h : l <+: σ j) : (σ.cut j l.length).put j l = σ := by
  obtain ⟨r, h⟩ := h
  ext k : 1
  by_cases e : k = j <;> simp [e, ← h]

theorem Le.put (h : σ.Le H) (le : H + l.length ≤ H') : (σ.put j l).Le H' := fun k => by
  rw [put_apply]; split
  · exact le_trans (by rw [List.length_append, Nat.cast_add, add_comm]; exact add_le_add_left (h k) _) le
  · exact (h k).trans (le_self_add.trans le)
theorem Le.of_put (h : (σ.put j l).Le H) : σ.Le H := fun k =>
  le_trans (Nat.cast_le.2 (by rw [put_apply]; split <;> simp)) (h k)
theorem Le.pop (h : σ.Le H) : (σ.pop j).Le H := fun k => le_trans (Nat.cast_le.2 (by
  by_cases e : k = j <;> simp [e])) (h k)

end St

end Tape

end QL
