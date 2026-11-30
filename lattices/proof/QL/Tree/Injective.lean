/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Decode

/-! # Canonical encodings (P01 Definition C.2) determine the object

The types with a decoding (`Dec`) need no proof of their own. -/

public section

namespace QL

variable {α β ι κ : Type} [Enc α] [Enc β]

theorem enc_inj [Enc.Injective α] {a b : α} : enc a = enc b ↔ a = b := Enc.Injective.inj.eq_iff

/-- The objects are written as their images under an injective map. -/
theorem Enc.Injective.of_comp [Enc.Injective β] {f : α → β} (hf : f.Injective) (e : ∀ a, enc a = enc (f a)) :
    Enc.Injective α := ⟨fun a b h => hf (inj ((e a).symm.trans (h.trans (e b))))⟩

instance : Enc.Injective Empty := ⟨nofun⟩
instance : Enc.Injective UnaryNumber := ⟨fun ⟨m⟩ ⟨n⟩ h => by simpa using congrArg BinaryTree.un h⟩
instance [Enc.Injective α] [Enc.Injective β] : Enc.Injective (α ⊕ β) :=
  ⟨fun a b h => by cases a <;> cases b <;> simp_all [enc_inj]⟩
instance [Enc.Injective α] : Enc.Injective (Option α) := ⟨fun a b h => by cases a <;> cases b <;> simp_all [enc_inj]⟩
instance [Enc.Injective α] {P : α → Prop} : Enc.Injective {a // P a} := .of_comp Subtype.val_injective fun _ => rfl
instance [Enc.Injective α] {γ : α → Type} [∀ a, Enc (γ a)] [∀ a, Enc.Injective (γ a)] : Enc.Injective (Σ a, γ a) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ h => by
    obtain ⟨h, h'⟩ := BinaryTree.cons.inj h
    obtain rfl := Enc.Injective.inj h
    exact congrArg (Sigma.mk _) (Enc.Injective.inj h')⟩
instance {n : ℕ} : Enc.Injective (Fin n) := .of_comp Fin.val_injective fun _ => rfl
instance {β : ι → Type} [Enumeration ι] [Enc ι] [∀ i, Enc (β i)] [∀ i, Enc.Injective (β i)] :
    Enc.Injective (∀ i, β i) :=
  ⟨fun f g h => funext fun i => by
    have key : ∀ l : List ι, enc (l.map fun i => (⟨i, f i⟩ : Σ i, β i)) = enc (l.map fun i => (⟨i, g i⟩ : Σ i, β i)) →
        ∀ i ∈ l, f i = g i := fun l h => by
      induction l with
      | nil => nofun
      | cons j l ih =>
        obtain ⟨h, h'⟩ := BinaryTree.cons.inj h
        exact List.forall_mem_cons.2 ⟨Enc.Injective.inj (BinaryTree.cons.inj h).2, ih h'⟩
    exact key _ h i (Enumeration.complete i)⟩
instance {R : Type} [Enumeration ι] [Enc ι] [Enumeration κ] [Enc κ] [Enc R] [Enc.Injective R] :
    Enc.Injective (Matrix ι κ R) :=
  inferInstanceAs (Enc.Injective (ι → κ → R))
instance [Enumeration α] [Enc.Injective β] : Enc.Injective (α ≃ β) := .of_comp DFunLike.coe_injective fun _ => rfl

end QL
