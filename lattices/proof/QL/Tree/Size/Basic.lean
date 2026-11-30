/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Enc

/-! # The sizes of bits, tests, numbers in unary, pairs, sums and options -/

public section

namespace QL

variable {α β : Type} [Enc α] [Enc β] {k : ℕ}

theorem leafCount_unit (u : Unit) : leafCount u = 1 := rfl

theorem leafCount_bool_le (b : Bool) : leafCount b ≤ 2 := by cases b <;> decide

theorem leafCount_prop_le (p : Prop) : leafCount p ≤ 2 := leafCount_bool_le _

theorem leafCount_un (u : UnaryNumber) : leafCount u = u.n + 1 := BinaryTree.size_ofUnary _

theorem leafCount_un_mk (n : ℕ) : leafCount (UnaryNumber.mk n) = n + 1 := leafCount_un _

theorem leafCount_pair (a : α) (b : β) : leafCount (a, b) = leafCount a + leafCount b := rfl

theorem leafCount_prod (p : α × β) : leafCount p = leafCount p.1 + leafCount p.2 := rfl

theorem leafCount_sigma {γ : α → Type} [∀ a, Enc (γ a)] (p : Σ a, γ a) : leafCount p = leafCount p.1 + leafCount p.2 :=
  rfl

theorem leafCount_subtype {P : α → Prop} (x : {a // P a}) : leafCount x = leafCount x.1 := rfl

theorem leafCount_option_le {o : Option α} (h : ∀ a, o = some a → leafCount a ≤ k) : leafCount o ≤ k + 2 := by
  cases o with
  | none => exact Nat.le_add_left ..
  | some a => exact (Nat.add_comm ..).trans_le (Nat.add_le_add_right (h a rfl) 2)

theorem leafCount_iterate_le {f : α → α} (h : ∀ x, leafCount (f x) ≤ leafCount x + k) (x : α) (j : ℕ) :
    leafCount (f^[j] x) ≤ leafCount x + j * k := by
  induction j with
  | zero => simp
  | succ j ih => grw [Function.iterate_succ_apply', h, ih, add_mul, one_mul, add_assoc]

end QL
