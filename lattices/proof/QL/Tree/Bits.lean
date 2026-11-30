/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Prefix
public import QL.Tree.Injective
public import PaperDefs.Common.Programs
import Crypto.Words.Memory

/-! # The string of an object and its length -/

public section

namespace QL

variable {α β : Type} [Enc α] [Enc β]

theorem bitsOf_eq (a : α) : bitsOf a = (enc a).prefixCode := (rfl)

theorem bitsOf_injective [Enc.Injective α] : Function.Injective (bitsOf : α → List Bool) :=
  BinaryTree.injective_prefixCode.comp Enc.Injective.inj

theorem length_bitsOf (a : α) : (bitsOf a).length + 1 = 2 * leafCount a := bitsOf_eq a ▸ BinaryTree.length_prefixCode _

theorem bitSize_pair (a : α) (b : β) : bitSize (a, b) = bitSize a + bitSize b + 1 :=
  congrArg (· + 1) List.length_append

theorem length_bitsOf_le (a : α) : (bitsOf a).length ≤ 2 * leafCount a := (Nat.le_succ _).trans_eq (length_bitsOf a)

theorem leafCount_le_length_bitsOf (a : α) : leafCount a ≤ (bitsOf a).length := by
  have word : (bitsOf a).length + 1 = 2 * leafCount a := length_bitsOf a
  omega

theorem length_wordsOf_eq (a : α) : (wordsOf a).length = (bitSize a + 63) / 64 := Crypto.length_toWords _

theorem length_wordsOf_le_bitSize (a : α) : (wordsOf a).length ≤ bitSize a :=
  (Crypto.length_toWords _).trans_le (Crypto.words_le _)

variable [Enc.Injective β] {y y' : β} {l : List Bool}

theorem eq_of_bitsOf_prefix (h : bitsOf y <+: l) (h' : bitsOf y' <+: l) : y = y' :=
  Enc.Injective.inj (BinaryTree.eq_of_prefixCode_prefix (bitsOf_eq y ▸ h) (bitsOf_eq y' ▸ h'))

theorem eq_of_marked_prefix (h : true :: bitsOf y <+: l) (h' : true :: bitsOf y' <+: l) : y = y' := by
  obtain ⟨_, rfl⟩ := h
  exact eq_of_bitsOf_prefix (List.prefix_append ..) (List.cons_prefix_cons.1 h').2

end QL
