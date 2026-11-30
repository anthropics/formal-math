/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Basic
public import PaperDefs.Common.Encodings

/-! # The trees of bits, pairs, sums, options, lists and tests -/

public section

namespace QL

open QL.BinaryTree

variable {α β : Type} [Enc α] [Enc β]

open Classical in
/-- A proposition is written as its truth value. -/
noncomputable instance : Enc Prop := ⟨fun p => enc (decide p)⟩

/-- Every value is written as the empty tree. It serves proofs on laws and values of texts, which do not depend on how
the recorded values are written. -/
@[expose, instance_reducible] def Enc.unread (α : Type) : Enc α := ⟨fun _ => .nil⟩

theorem enc_val (t : BinaryTree) : enc t = t := rfl
@[simp] theorem enc_un (n : ℕ) : enc (UnaryNumber.mk n) = ofUnary n := rfl
@[simp] theorem enc_true : enc true = nil ⫶ nil := rfl
@[simp] theorem enc_false : enc false = nil := rfl
theorem enc_prop (p : Prop) [Decidable p] : enc p = enc (decide p) := by
  change enc (@decide p (Classical.propDecidable p)) = _; congr
@[simp] theorem enc_mk (a : α) (b : β) : enc (a, b) = enc a ⫶ enc b := rfl
@[simp] theorem enc_inl (a : α) : enc (.inl a : α ⊕ β) = nil ⫶ enc a := rfl
@[simp] theorem enc_inr (b : β) : enc (.inr b : α ⊕ β) = (nil ⫶ nil) ⫶ enc b := rfl
@[simp] theorem enc_none : enc (none : Option α) = nil ⫶ nil := rfl
@[simp] theorem enc_some (a : α) : enc (some a) = (nil ⫶ nil) ⫶ enc a := rfl
@[simp] theorem enc_nil : enc ([] : List α) = nil := rfl
@[simp] theorem enc_cons (a : α) (l : List α) : enc (a :: l) = enc a ⫶ enc l := rfl

theorem enc_eq_list (l : List α) : enc l = list (l.map enc) := (rfl)

theorem enc_bits (l : List Bool) : enc l = bits l := (rfl)

theorem enc_map_congr {ι : Type} {l : List ι} {f : ι → α} {g : ι → β}
    (h : ∀ x ∈ l, enc (f x) = enc (g x)) : enc (l.map f) = enc (l.map g) := by
  induction l <;> simp_all

/-- A map that keeps the encodings. -/
theorem enc_map_same {e : α → β} (he : ∀ x, enc (e x) = enc x) (u : List α) :
    enc (u.map e) = enc u := by
  induction u <;> simp [*]

theorem enc_map_val {Q : α → Prop} (u : List {x // Q x}) : enc (u.map Subtype.val) = enc u :=
  enc_map_same (fun _ => by rfl) u

theorem enc_map_enc (u : List α) : enc (u.map enc) = enc u := enc_map_same (fun _ => by rfl) u

theorem enc_map_finVal {n : ℕ} (u : List (Fin n)) : enc (u.map Fin.val) = enc u := enc_map_same (fun _ => by rfl) u

theorem BinaryTree.enc_items (v : BinaryTree) : enc v.items = v := by induction v <;> simp [items, enc_val, *]

theorem BinaryTree.items_enc (l : List α) : (enc l).items = l.map enc := items_list _

/-- A list of leaves is a number in unary. -/
theorem enc_replicate {a : α} (e : enc a = nil) (n : ℕ) : enc (List.replicate n a) = ofUnary n := by
  induction n <;> simp [List.replicate, ofUnary_zero, ofUnary_succ, *]

theorem enc_replicate_false (n : ℕ) : enc (List.replicate n false) = enc (UnaryNumber.mk n) := enc_replicate rfl n

theorem enc_replicate_unit (n : ℕ) : enc (List.replicate n ()) = ofUnary n := rfl

theorem enc_unary (n : ℕ) : enc (unary n) = enc (UnaryNumber.mk n) := rfl

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n := List.length_replicate

end QL
