/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Forall2
import Mathlib.Order.Lattice
import Mathlib.Data.Nat.Basic

/-! # Lemmas on lists -/

namespace Crypto

public theorem sum_map_flatMap {β γ M : Type*} [AddMonoid M] (l : List β) (f : β → List γ) (g : γ → M) :
    ((l.flatMap f).map g).sum = (l.map fun b => ((f b).map g).sum).sum := by
  induction l <;> simp [*]

/-- A member of the left list of a pointwise relation has a related member on the right. -/
public theorem forall₂_mem_left {α β : Type _} {S : α → β → Prop} {l₁ : List α} {l₂ : List β} (h : List.Forall₂ S l₁ l₂)
    {a : α} (ha : a ∈ l₁) : ∃ b ∈ l₂, S a b := by
  induction h with
  | nil => cases ha
  | cons hab _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., hab⟩
    · obtain ⟨b, hb, hS⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, hS⟩

@[inherit_doc forall₂_mem_left]
public theorem forall₂_mem_right {α β : Type _} {S : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ S l₁ l₂) {b : β} (hb : b ∈ l₂) : ∃ a ∈ l₁, S a b :=
  forall₂_mem_left h.flip hb

/-- Lists with the same images: a member of the left list has a partner on the right. -/
public theorem exists_of_map_eq {α β γ : Type _} {l : List α} {l' : List β} {f : α → γ} {g : β → γ}
    (h : l.map f = l'.map g) {a : α} (ha : a ∈ l) : ∃ b ∈ l', g b = f a :=
  List.mem_map.1 (h ▸ List.mem_map_of_mem ha)

public theorem foldr_and {l : List Bool} {c : Bool} : l.foldr and c ↔ (∀ b ∈ l, b = true) ∧ c := by
  induction l <;> simp [*, and_assoc]

section
variable {α : Type*} [LinearOrder α] {l : List α} {x y T : α}

public theorem foldr_max_le_iff : l.foldr max y ≤ T ↔ y ≤ T ∧ ∀ b ∈ l, b ≤ T := by
  induction l <;> simp [*, and_left_comm]

public theorem le_foldr_max (h : x ∈ l) : x ≤ l.foldr max y := (foldr_max_le_iff.1 le_rfl).2 x h

end

public theorem forall_mem_cons_of {α : Type} {p : α → Prop} {a : α} {l : List α} (h : p a) (hl : ∀ x ∈ l, p x) :
    ∀ x ∈ a :: l, p x :=
  List.forall_mem_cons.2 ⟨h, hl⟩

end Crypto
