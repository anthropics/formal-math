/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Injective

/-! # Trees that encode objects -/

public section

namespace QL

open QL.BinaryTree

/-- `w` is the encoding of an object with the property `P`. -/
@[expose] def Spells {α : Type} [Enc α] (w : BinaryTree) (P : α → Prop) : Prop := ∃ a, enc a = w ∧ P a

variable {α β : Type} [Enc α] [Enc β] {w : BinaryTree}

theorem spells_iff_dec [Dec α] {P : α → Prop} : Spells w P ↔ enc (dec w : α) = w ∧ P (dec w) :=
  ⟨fun ⟨_, e, h⟩ => by simpa [← e] using h, fun h => ⟨_, h⟩⟩

theorem spells_sigma {γ : α → Type} [∀ a, Enc (γ a)] {P : (Σ a, γ a) → Prop} :
    Spells w P ↔ w ≠ nil ∧ Spells w.hd fun a => Spells w.tl fun b => P ⟨a, b⟩ := by
  constructor
  · rintro ⟨p, rfl, h⟩
    exact ⟨nofun, p.1, rfl, p.2, rfl, h⟩
  · cases w with
    | nil => exact fun h => (h.1 rfl).elim
    | cons =>
      rintro ⟨-, a, rfl, b, rfl, h⟩
      exact ⟨⟨a, b⟩, rfl, h⟩

theorem spells_prod {P : α × β → Prop} :
    Spells w P ↔ w ≠ nil ∧ Spells w.hd fun a => Spells w.tl fun b => P (a, b) :=
  Iff.trans ⟨fun ⟨p, h⟩ => ⟨⟨p.1, p.2⟩, h⟩, fun ⟨p, h⟩ => ⟨(p.1, p.2), h⟩⟩
    (spells_sigma (γ := fun _ => β) (P := fun p => P (p.1, p.2)))

theorem spells_sum : (Spells w fun _ : α ⊕ β => True) ↔ ¬w = .nil ∧
    (w.hd = .nil ∧ (Spells w.tl fun _ : α => True) ∨ w.hd = .nil ⫶ .nil ∧ Spells w.tl fun _ : β => True) := by
  refine ⟨fun ⟨a, e, _⟩ => by cases a <;> simp [← e, Spells], fun ⟨ne, cases⟩ => ?_⟩
  obtain _ | ⟨u, v⟩ := w
  · exact (ne rfl).elim
  · obtain ⟨rfl, a, rfl, -⟩ | ⟨rfl, b, rfl, -⟩ := cases
    exacts [⟨.inl a, rfl, trivial⟩, ⟨.inr b, rfl, trivial⟩]

theorem spells_list {P : α → Prop} : (Spells w fun l : List α => ∀ a ∈ l, P a) ↔ ∀ v ∈ w.items, Spells v P := by
  refine ⟨fun ⟨l, e, h⟩ v hv => ?_, fun h => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (items_enc l ▸ e ▸ hv)
    exact ⟨a, rfl, h a ha⟩
  · induction w with
    | nil => exact ⟨[], rfl, nofun⟩
    | cons u v _ ih =>
      obtain ⟨⟨a, rfl, ha⟩, h'⟩ := List.forall_mem_cons.1 h
      obtain ⟨l, rfl, hl⟩ := ih h'
      exact ⟨a :: l, rfl, List.forall_mem_cons.2 ⟨ha, hl⟩⟩

theorem spells_fin {n : ℕ} {P : Fin n → Prop} : Spells w P ↔ Spells w fun m : ℕ => ∃ h : m < n, P ⟨m, h⟩ :=
  ⟨fun ⟨j, e, h⟩ => ⟨j, e, j.2, h⟩, fun ⟨_, e, _, h⟩ => ⟨_, e, h⟩⟩

open Classical in
/-- The object that a tree encodes, or `d`. -/
@[expose, instance_reducible] noncomputable def decOr {α : Type} [Enc α] [Enc.Injective α] (d : α) : Dec α :=
  ⟨fun v => if h : Spells v fun _ : α => True then h.choose else d, fun x =>
    have spelt : Spells (enc x) fun _ : α => True := ⟨x, rfl, trivial⟩
    (dite_eq_left spelt).trans (Enc.Injective.inj spelt.choose_spec.1)⟩

end QL
