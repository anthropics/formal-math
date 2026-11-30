/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Bits.BitVec
public import QLStatement.Base.Machine.Bits
import QL.Comb.List.Blocks
import Batteries.Data.BitVec.Lemmas
import Crypto.Words.BitVec
import Crypto.Words.Memory

/-! # Bits in the words of the machine -/

public section

namespace QL

open Crypto
open Common (word)

variable {b m : ℕ} {l : List Bool}

theorem headD_bitList (a : Word) : (bitList a).headD false = a.getLsbD 0 := rfl

theorem getD_toWords (x : BitVec b) (i : ℕ) : (toWords x).getD i 0 = x.extractLsb' (64 * i) 64 := by
  obtain inside | beyond := lt_or_ge i (toWords x).length
  · rw [List.getD_eq_getElem _ _ inside, getElem_toWords]
  · rw [List.getD_eq_default _ _ beyond, extractLsb'_of_le _ _ (by simp [words_eq] at beyond; omega)]

theorem setWidth_readBits (le : m ≤ b) (μ : ℕ → Word) (v : ℕ) : (readBits μ v b).setWidth m = readBits μ v m :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    rw [BitVec.getLsbD_setWidth, getLsbD_readBits _ _ _ _ hi, getLsbD_readBits _ _ _ _ (hi.trans_le le)]
    simp [hi]

namespace Tape

/-- The bits of words, the lowest first. -/
@[expose] def unpack (ws : List Word) : List Bool := ws.flatMap bitList

/-- Bits in words, filled up with zeros. -/
@[expose] def pack (l : List Bool) : List Word := toWords (BitVec.ofFnLE fun i : Fin l.length => l[i])

theorem length_bitList_word (a : Word) : (bitList a).length = 64 := length_bitList a

theorem unpack_cons (a : Word) (ws : List Word) : unpack (a :: ws) = bitList a ++ unpack ws := rfl

@[simp] theorem length_unpack (ws : List Word) : (unpack ws).length = 64 * ws.length :=
  (List.length_flatMap_of_forall fun a _ => length_bitList_word a).trans (Nat.mul_comm ..)

theorem getD_unpack (ws : List Word) (i : ℕ) : (unpack ws).getD i false = (ws.getD (i / 64) 0).getLsbD (i % 64) := by
  have entry := List.getElem?_flatMap_div (l := ws) (fun a _ => length_bitList_word a) (by decide) i
  have lt : i % 64 < wordBits := Nat.mod_lt i (by decide)
  rw [unpack, List.getD_eq_getElem?_getD, entry, List.getD_eq_getElem?_getD]
  cases ws[i / 64]? <;> simp [lt, -List.ofFn_succ]

theorem getD_unpack_readWords {μ : ℕ → Word} {v i : ℕ} (h : i < 64 * m) :
    (unpack (readWords μ v m)).getD i false = (μ (v + i / 64)).getLsbD (i % 64) := by
  rw [getD_unpack]
  simp [readWords, show i / 64 < m by omega]

theorem word_eq_pack (l : List Bool) : toWords (word l.length l) = pack l := by
  simp [pack, word]

theorem length_pack (l : List Bool) : (pack l).length = (l.length + 63) / 64 := length_toWords _

theorem getLsbD_pack (l : List Bool) (j : ℕ) : ((pack l).getD (j / 64) 0).getLsbD (j % 64) = l.getD j false := by
  rw [pack, getLsbD_getD_toWords]
  rcases Nat.lt_or_ge j l.length with h | h
  · simp [h]
  · rw [BitVec.getLsbD_of_ge _ _ h, List.getD_eq_default _ _ h]

theorem getLsbD_getD_pack (l : List Bool) (k : ℕ) {i : ℕ} (hi : i < 64) :
    ((pack l).getD k 0).getLsbD i = l.getD (64 * k + i) false := by
  rw [← getLsbD_pack, show (64 * k + i) / 64 = k by omega, show (64 * k + i) % 64 = i by omega]

theorem unpack_pack (l : List Bool) : unpack (pack l) = l ++ .replicate (64 * (pack l).length - l.length) false := by
  have len := length_pack l
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  rw [← List.getD_eq_getElem _ false h₁, getD_unpack, getLsbD_pack]
  rcases Nat.lt_or_ge i l.length with h | h <;> simp [h, Nat.not_lt.2]

theorem unpack_append (ws ws' : List Word) : unpack (ws ++ ws') = unpack ws ++ unpack ws' := List.flatMap_append

theorem prefix_of_unpack {ws ws' : List Word} (h : unpack ws <+: unpack ws') : ws <+: ws' := by
  induction ws generalizing ws' with
  | nil => exact List.nil_prefix
  | cons x ws ih =>
    obtain _ | ⟨y, ws'⟩ := ws'
    · simpa using h.length_le
    obtain ⟨rest, e⟩ := h
    rw [unpack_cons, unpack_cons, List.append_assoc] at e
    obtain ⟨same_bits, same_rest⟩ := List.append_inj e (by rw [length_bitList_word, length_bitList_word])
    exact List.cons_prefix_cons.2 ⟨bitList_injective same_bits, ih ⟨rest, same_rest⟩⟩

theorem injective_unpack : Function.Injective unpack := fun ws ws' h =>
  (prefix_of_unpack (h ▸ List.prefix_rfl)).eq_of_length (by simpa using congrArg List.length h)

theorem unpack_replicate (k : ℕ) (b : Bool) : unpack (.replicate k (.fill 64 b)) = .replicate (64 * k) b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, unpack_cons, ih, Nat.mul_succ, Nat.add_comm, List.replicate_add]
    cases b <;> rfl

theorem unpack_toWords (x : BitVec (64 * m)) : unpack (toWords x) = bitList x := by
  refine List.ext_getElem (by rw [length_unpack, length_toWords_mul, length_bitList]) fun j _ _ => ?_
  rw [← List.getD_eq_getElem _ false, getD_unpack, getLsbD_getD_toWords]
  simp only [bitList, List.getElem_ofFn]

/-- Words whose bits are `l` and fewer than `64` zeros. -/
theorem pack_eq {ws : List Word} {k : ℕ} (h : unpack ws = l ++ .replicate k false) (few : k < 64) : pack l = ws := by
  have count : 64 * ws.length = l.length + k := by simpa using congrArg List.length h
  refine injective_unpack ?_
  rw [unpack_pack, h, length_pack, show 64 * ((l.length + 63) / 64) - l.length = k by omega]

theorem pack_unpack (ws : List Word) : pack (unpack ws) = ws := pack_eq (k := 0) (by simp) (by decide)

theorem pack_eq_cons (h : l ≠ []) : pack l = word 64 l :: pack (l.drop 64) := by
  have pos := List.length_pos_iff.2 h
  refine List.ext_getElem (by simp [length_pack]; omega) fun i h₁ h₂ => BitVec.eq_of_getLsbD_eq fun j hj => ?_
  rw [← List.getD_eq_getElem _ 0 h₁, ← List.getD_eq_getElem _ 0 h₂, getLsbD_getD_pack _ _ hj]
  cases i with
  | zero => simp [word, show j < 64 from hj]
  | succ i => rw [List.getD_cons_succ, getLsbD_getD_pack _ _ hj]; simp [Nat.mul_succ, Nat.add_comm, Nat.add_left_comm]

end Tape

end QL
