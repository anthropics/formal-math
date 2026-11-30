/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings

/-! Encodings that determine the object; the number of leaves of a tree; numbers in unary. -/

@[expose] public section

namespace QL

/-- The encoding determines the object. -/
class Enc.Injective (α : Type) [Enc α] : Prop where
  inj : Function.Injective (enc : α → BinaryTree)

/-- The number of leaves. -/
def BinaryTree.size : BinaryTree → ℕ
  | nil => 1
  | a ⫶ b => a.size + b.size

variable {α : Type} [Enc α]

/-- The number of leaves of the tree; its string has `2 * leafCount a - 1` bits. -/
abbrev leafCount (a : α) : ℕ := (enc a).size

/-- The tree of `unary n`. -/
def BinaryTree.ofUnary (n : ℕ) : BinaryTree := enc (unary n)

/-- A number that is written in unary. -/
structure UnaryNumber : Type where
  n : ℕ

instance : Enc UnaryNumber := ⟨fun n => .ofUnary n.n⟩

end QL
