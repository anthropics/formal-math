/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Strings
public import Crypto.Machine.CallCost
public import Crypto.Words.Vector
import Crypto.Words.Memory
import Batteries.Data.BitVec.Lemmas
import Mathlib.Data.List.GetD

/-! # Bit strings and words; a bit string as the input of a run -/

namespace Crypto.Complexity

open Prog

/-! ## The bits of a word -/

/-- A word of `n` bits has `n` bits. -/
@[simp] public theorem length_bitList {n : ℕ} (x : BitVec n) : (bitList x).length = n := by simp [bitList]

/-- They are its bits. -/
@[simp] public theorem getElem_bitList {n : ℕ} (x : BitVec n) (i : ℕ) (hi : i < (bitList x).length) :
    (bitList x)[i] = x.getLsbD i := by
  simp only [bitList, List.getElem_map, List.getElem_range]

/-- The bits of the word of a string are the string. -/
@[simp] public theorem bitList_ofBoolListLE (x : List Bool) : bitList (BitVec.ofBoolListLE x) = x :=
  List.ext_getElem (length_bitList _) fun i _ hi => by
    rw [getElem_bitList, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem _ _ hi]

/-- What holds of the word of every string holds of every word. -/
public theorem forall_bitVec {Φ : (n : ℕ) → BitVec n → Prop} (h : ∀ x : List Bool, Φ x.length (.ofBoolListLE x))
    (n : ℕ) (x : BitVec n) : Φ n x := by
  have e := length_bitList x
  have : x = (BitVec.ofBoolListLE (bitList x)).cast e := BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem _ _ (e.symm ▸ hi), getElem_bitList]
  rw [this]
  generalize bitList x = l at e
  subst e
  exact h l

/-! ## The memory at the start -/

variable (x : List Bool)

/-- The number of words of an input. -/
@[simp] public theorem length_inputWords : (inputWords x).length = words x.length := length_toWords _

/-- The words of a string, from its bits. -/
public theorem toWords_ofFnLE {n : ℕ} (h : x.length = n) :
    toWords (.ofFnLE fun i : Fin n => x.getD i false) = inputWords x := by
  subst h
  exact congrArg _ (BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [BitVec.getLsbD_ofFnLE, dite_eq_left hi, BitVec.getLsbD_ofBoolListLE])

/-- The first words of the memory are the input. -/
public theorem readWords_input : readWords (memOf (inputWords x)) 0 (words x.length) = inputWords x :=
  length_inputWords x ▸ readWords_writeAt (fun _ => 0) 0 _

/-- Bit `i` of the memory is bit `i` of the string, and 0 past its end. -/
public theorem getLsbD_input (i : ℕ) : (memOf (inputWords x) (i / 64)).getLsbD (i % 64) = x.getD i false :=
  (getLsbD_getD_toWords _ i).trans (BitVec.getLsbD_ofBoolListLE ..)

/-- The same, by word and place in the word. -/
public theorem getLsbD_input_add (a : ℕ) {j : ℕ} (hj : j < 64) :
    (memOf (inputWords x) a).getLsbD j = x.getD (64 * a + j) false := by
  rw [← getLsbD_input, show (64 * a + j) / 64 = a by omega, show (64 * a + j) % 64 = j by omega]

/-- A memory with the bits of the string in its first words holds it as an input. -/
public theorem readWords_eq_input {M : ℕ → Word}
    (h : ∀ j < words x.length, ∀ i < 64, (M j).getLsbD i = x.getD (64 * j + i) false) :
    readWords M 0 (words x.length) = inputWords x :=
  .trans (List.map_congr_left fun j hj => BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [Nat.zero_add, h j (List.mem_range.1 hj) i hi, getLsbD_input_add x j hi]) (readWords_input x)

/-- Any number of words that hold the input spell it. -/
public theorem testBit_natOfWords_input {a : ℕ} (h : words x.length ≤ a) (i : ℕ) :
    (natOfWords fun j : Fin a => memOf (inputWords x) j).testBit i = x.getD i false := by
  have := le_words_mul x.length
  rw [testBit_natOfWords]
  split
  exacts [getLsbD_input x i, (List.getD_eq_default _ _ (by omega)).symm]

end Crypto.Complexity
