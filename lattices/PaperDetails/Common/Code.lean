/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import PaperDetails.Common.Enumeration
public import PaperDefs.Common.Encodings
public import PaperDetails.Common.Tree

/-! How bijections are written. Bits, pairs, lists and natural numbers are determined by their trees. -/

@[expose] public section

namespace QL

/-- A bijection is written as a function. -/
instance {J K : Type} [Enumeration J] [Enc J] [Enc K] : Enc (J ≃ K) := ⟨fun e => enc (⇑e)⟩

variable {α β : Type} [Enc α] [Enc β] [Enc.Injective α] [Enc.Injective β]

instance instInjectiveBool : Enc.Injective Bool :=
  ⟨fun a b h => by cases a <;> cases b <;> first | rfl | cases h⟩

instance instInjectiveProd : Enc.Injective (α × β) :=
  ⟨fun _ _ h => Prod.ext (Enc.Injective.inj (BinaryTree.cons.inj h).1) (Enc.Injective.inj (BinaryTree.cons.inj h).2)⟩

instance instInjectiveList : Enc.Injective (List α) := ⟨fun a b h => by
  induction a generalizing b with
  | nil => cases b <;> first | rfl | exact nomatch h
  | cons x a ih =>
    obtain _ | ⟨y, b⟩ := b
    · exact nomatch h
    · exact congrArg₂ _ (Enc.Injective.inj (BinaryTree.cons.inj h).1) (ih _ (BinaryTree.cons.inj h).2)⟩

instance instInjectiveNat : Enc.Injective ℕ := ⟨fun a b h => by
  have value (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
    induction n using Nat.binaryRec' with
    | zero => rfl
    | bit b n h ih => rw [Nat.bits_append_bit n b h, List.foldr_cons, ih]
  rw [← value a, (Enc.Injective.inj h : a.bits = b.bits), value]⟩

end QL
