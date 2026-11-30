/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings
import QL.Comb.List.Basic
import QL.Num.Bits.Basic
import Batteries.Data.BitVec.Lemmas
public import PaperDetails.Common.Strings

/-! # Bit vectors and their lists of bits -/

public section

namespace QL

open Common (word)

variable {b m : ℕ} {l : List Bool}

@[simp] theorem length_bitList (x : BitVec b) : (bitList x).length = b := List.length_ofFn

theorem getD_bitList_append (x : BitVec b) (l : List Bool) (i : ℕ) :
    (bitList x ++ l).getD i false = if i < b then x.getLsbD i else l.getD (i - b) false := by
  split
  · next h => rw [List.getD_append _ _ _ _ (by simpa)]; simp [bitList, h]
  · next h => rw [List.getD_append_right _ _ _ _ (by simpa using h), length_bitList]

theorem getLsbD_word (b : ℕ) (l : List Bool) (i : ℕ) :
    (word b l).getLsbD i = (decide (i < b) && l.getD i false) := by
  rw [word, BitVec.getLsbD_ofFnLE]; split <;> simp [*]

theorem word_eq_ofNat (b : ℕ) (l : List Bool) : word b l = .ofNat b (natOfBits l) :=
  BitVec.eq_of_getLsbD_eq fun i _ => by rw [getLsbD_word, BitVec.getLsbD_ofNat, testBit_natOfBits]

theorem bitList_eq_lowBits (x : BitVec b) : bitList x = lowBits b x.toNat := (List.map_range_eq_ofFn ..).symm

theorem word_bits (b n : ℕ) : word b n.bits = .ofNat b n := by rw [word_eq_ofNat, natOfBits_bits]

theorem ofBoolListLE_eq (l : List Bool) : BitVec.ofBoolListLE l = word l.length l :=
  BitVec.eq_of_getLsbD_eq fun j hj => by rw [getLsbD_word, BitVec.getLsbD_ofBoolListLE]; simp [hj]

theorem word_bitList_append (h : m ≤ b) (x : BitVec b) (l : List Bool) : word m (bitList x ++ l) = x.setWidth m :=
  BitVec.eq_of_getLsbD_eq fun i hi => by rw [getLsbD_word, getD_bitList_append]; simp [hi, hi.trans_le h]

theorem word_bitList (x : BitVec b) (l : List Bool) : word b (bitList x ++ l) = x :=
  (word_bitList_append le_rfl x l).trans x.setWidth_eq

theorem bitList_injective : (bitList (n := b)).Injective := fun x y e => by
  rw [← word_bitList x [], e, word_bitList]

theorem setWidth_word (h : l.length ≤ b ∨ m ≤ b) : (word b l).setWidth m = word m l :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    simp only [BitVec.getLsbD_setWidth, getLsbD_word, List.getD_eq_getElem?_getD]
    grind

theorem bitList_word (b : ℕ) (l : List Bool) : bitList (word b l) = l.takeD b false := by
  rw [bitList_eq_lowBits, word_eq_ofNat, BitVec.toNat_ofNat, lowBits_mod, lowBits_natOfBits]

theorem bitList_word_of_le (h : l.length ≤ b) : bitList (word b l) = l ++ .replicate (b - l.length) false :=
  (bitList_word b l).trans (List.takeD_of_length_le h)

theorem bitList_word_of_length (h : l.length = b) : bitList (word b l) = l :=
  (bitList_word b l).trans (List.takeD_of_length_eq h)

theorem prefix_bitList_word_append (h : l.length ≤ b) (l' : List Bool) : l <+: bitList (word b (l ++ l')) := by
  rw [bitList_word, List.takeD_eq_take_append, List.append_assoc, List.take_append, List.take_of_length_le h]
  exact List.prefix_append ..

theorem prefix_bitList_word (h : l.length ≤ b) : l <+: bitList (word b l) := by
  simpa using prefix_bitList_word_append h []

end QL
