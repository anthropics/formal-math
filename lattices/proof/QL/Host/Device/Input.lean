/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Sizes.Two
public import QL.Data.Index.Words
import Crypto.Words.Memory
import Batteries.Data.BitVec.Lemmas
public import QL.Run.Short.Basic
public import QL.Host.Device.Carries
public import QL.Host.Device.Prologue
import QL.Data.Basic.Prefix
import QL.Num.Nat.Pow

/-! # What a program reads off its level and its input; the rounds at a level -/

public section

namespace QL

namespace Machine

open Crypto (Word readWords toWords)
open Crypto.Prog (memOf)
open Tape

variable {κ L : ℕ}

/-- The bits of the first `L` words of an input. -/
@[expose] def inputBits (L : ℕ) (input : List Word) : List Bool :=
  List.ofFn fun i : Fin (64 * L) => (Crypto.wordsNum input).testBit i

@[simp] theorem length_inputBits (L : ℕ) (input : List Word) : (inputBits L input).length = 64 * L := List.length_ofFn

theorem getElem?_inputBits (L : ℕ) (input : List Word) (i : ℕ) :
    (inputBits L input)[i]? = if i < 64 * L then some ((input.getD (i / 64) 0).getLsbD (i % 64)) else none := by
  simp [inputBits, List.getElem?_ofFn, Crypto.testBit_wordsNum, Crypto.wordBits]

theorem take_inputBits (h : κ ≤ L) (input : List Word) :
    (inputBits L input).take (64 * κ) = inputBits κ input :=
  List.ext_getElem (by simp; omega) fun _ _ _ => by simp [inputBits]

theorem readWords_memOf (l : List Word) : readWords (memOf l) 0 l.length = l := Crypto.readWords_writeAt _ 0 l

theorem memOf_setWidth {m m' : ℕ} (le : m ≤ m') (x : BitVec m) : memOf (toWords (x.setWidth m')) = memOf (toWords x) :=
  funext fun i => (getD_toWords ..).trans ((Crypto.extractLsb'_setWidth_word x le i).trans (getD_toWords ..).symm)

theorem inputBits_eq (L : ℕ) (l : List Word) : inputBits L l = unpack (readWords (memOf l) 0 L) :=
  List.ext_getElem (by simp) fun j h₁ h₂ => by
    have inside : j / 64 < L := by simp at h₁; omega
    rw [← List.getD_eq_getElem _ false h₂, getD_unpack]
    simp [inputBits, Crypto.testBit_wordsNum, readWords, memOf, inside, Crypto.wordBits]

theorem inputBits_length (l : List Word) : inputBits l.length l = unpack l := by rw [inputBits_eq, readWords_memOf]

theorem inputBits_toWords (y : BitVec (64 * L)) : inputBits L (toWords y) = bitList y := by
  rw [inputBits, Crypto.wordsNum_toWords]
  rfl

theorem inputBits_pack (L : ℕ) (l : List Bool) : inputBits L (pack l) = bitList (word (64 * L) l) :=
  List.ext_getElem? fun i => by
    rw [getElem?_inputBits, getLsbD_pack]
    simp [bitList, word, List.getElem?_ofFn]

theorem inputBits_append {u : List Word} (h : u.length = κ) (L : ℕ) (v : List Word) :
    inputBits (κ + L) (u ++ v) = unpack u ++ inputBits L v := by
  subst h
  rw [inputBits_eq, inputBits_eq, ← unpack_append]
  refine congrArg _ (List.ext_getElem (by simp) fun i _ _ => ?_)
  by_cases low : i < u.length <;> simp [readWords, memOf, List.getElem_append, List.getElem?_append, low]

@[simp] theorem word_nil (m : ℕ) : word m [] = 0 :=
  BitVec.eq_of_getElem_eq fun _ _ => by simp [word, BitVec.getElem_ofFnLE]

/-- The first `κ` words of the input begin with `x`. -/
@[expose] def Begins (κ : ℕ) (input : List Word) (x : BinaryTree) : Prop := x.prefixCode <+: inputBits κ input

section
variable {input : List Word} {x : BinaryTree}

/-- An object of at most `64 κ` bits can be given in `κ` words. -/
theorem begins_word (h : x.prefixCode.length ≤ 64 * κ) :
    (toWords (word (64 * κ) x.prefixCode)).length = κ ∧ Begins κ (toWords (word (64 * κ) x.prefixCode)) x :=
  ⟨Crypto.length_toWords_mul _, by rw [Begins, inputBits_toWords]; exact prefix_bitList_word h⟩

theorem Begins.mono (h : Begins κ input x) (hL : κ ≤ L) : Begins L input x :=
  h.trans (take_inputBits hL input ▸ List.take_prefix ..)

theorem Begins.size_le (h : Begins κ input x) : x.size ≤ 32 * κ := by
  have word : x.prefixCode.length + 1 = 2 * x.size := x.length_prefixCode
  have fits : x.prefixCode.length ≤ 64 * κ := h.length_le.trans_eq (length_inputBits ..)
  omega

theorem Begins.pos (h : Begins κ input x) : 1 ≤ κ := by
  have pos : 0 < 32 * κ := x.size_pos.trans_le h.size_le
  omega

end

/-- A constant as a power of a number of bits that fill at least one word. -/
theorem two_pow_le_pow_div {b : ℕ} (hb : 64 ≤ b) (k : ℕ) : 2 ^ k ≤ b ^ (k / 6 + 1) :=
  calc 2 ^ k ≤ (2 ^ 6) ^ (k / 6 + 1) := by rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by omega)
    _ ≤ _ := Nat.pow_le_pow_left hb _

variable {ι : Type} {L : ι → ℕ} {input : ι → List Word}

/-- The program knows its level. -/
theorem top_level : PolyU (top L input) L :=
  ⟨Computes.inp.hd, (PBd.sz.add (.const 1)).of_le fun _ => (BinaryTree.size_ofUnary _).le⟩

/-- The program knows the bits of the words that it reads. -/
theorem top_bits : Poly (top L input) fun i => inputBits (L i) (input i) := by
  refine ⟨by simp only [enc_bits]; exact Computes.inp.tl, ?_⟩
  refine ((((PBd.const 64).mul .sz).mul (.const 2)).add (.const 1)).of_le fun i => ?_
  exact (leafCount_bits_le _).trans (by simp [mul_comm])

/-- The program knows what it starts from. -/
theorem top_start : Poly (top L input) fun i => start (L i) (input i) :=
  PolyT.congr (top_level.mk top_bits) fun _ => congrArg (_ ⫶ ·) (enc_bits _)

/-- The program knows the object with which its input begins. -/
theorem top_begins {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i} (h : ∀ i, Begins (L i) (input i) (enc (x i))) :
    Poly (top L input) x := top_bits.of_prefix h

/-- The situations of `top`, with bounds in the level `L` and, apart from it, in a size `n` of the input proper. -/
@[expose, reducible]
def apart (L n : ι → ℕ) (input : ι → List Word) : Ctx := .two ι (fun i => start (L i) (input i)) L n

theorem roundsAt_le_pow (a : ℕ × ℕ) (n : ℕ) : roundsAt a n ≤ (n + 2) ^ (a.1 + a.2) := by
  rw [roundsAt, pow_add]
  gcongr
  omega

theorem roundsAt_mono {a b : ℕ × ℕ} (h : a ≤ b) (n : ℕ) : roundsAt a n ≤ roundsAt b n :=
  Nat.mul_le_mul (Nat.pow_le_pow_right two_pos h.1) (Nat.pow_le_pow_right n.succ.succ_pos h.2)

/-- In powers of a number of bits that fill a word, the constant factor costs only a sixth part. -/
theorem roundsAt_le_bits (a : ℕ × ℕ) {n : ℕ} (word : 64 ≤ n) : roundsAt a n ≤ n ^ ((a.1 + a.2) / 6 + 1 + a.2) :=
  calc roundsAt a n ≤ 2 ^ a.1 * (2 * n) ^ a.2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2 ^ (a.1 + a.2) * n ^ a.2 := by rw [mul_pow, pow_add, mul_assoc]
    _ ≤ _ := pow_add n _ a.2 ▸ Nat.mul_le_mul_right _ (two_pow_le_pow_div word _)

theorem apart_le_top {n : ι → ℕ} : (apart L n input).Le (top L input) fun i => i := .of_sz .inp .one_of_two

theorem apart_begins {n : ι → ℕ} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i}
    (h : ∀ i, Begins (L i) (input i) (enc (x i))) : Poly (apart L n input) x := (top_begins h).le apart_le_top

end Machine

/-- At a level that is the `e`-th power of the length of the input, the degree in that size counts `1 / e`. -/
theorem Feas.of_two_pow {ι : Type} {L n : ι → ℕ} {inp : ι → BinaryTree} {S : ι → Interface} [∀ i, InterfaceCode (S i)]
    {β : ι → Type} [∀ i, Enc (β i)] {ans : ∀ i, AllowedAnswers (S i)} {t : ∀ i, Alg (S i) (β i)} {pace : Pace} {e : ℕ}
    (h : Feas (.two ι inp L n) ans t) (he : e ≠ 0) (le : ∀ i, (n i + 1) ^ e ≤ L i + 1) : Feas ⟨ι, inp, L⟩ ans t :=
  have ⟨c, K, L, Z, hK, hL, hZ, sim⟩ := h.program.run
  have ⟨m, hm, small⟩ := h.program.small
  have ⟨Q, hQ, short⟩ := h.asks
  have ⟨N, hN, brief⟩ := h.records
  have ⟨E, hE, few⟩ := h.timely
  ⟨⟨⟨c, K, L, Z, hK.of_two_pow he le, hL.of_two_pow he le, hZ.of_two_pow he le, sim⟩, m, hm.of_two_pow he le, small⟩,
    ⟨Q, hQ.of_two_pow he le, short⟩, ⟨N, hN.of_two_pow he le, brief⟩, E, hE.of_two_pow he le, few⟩

namespace PBd

variable {Γ : Ctx} {n : Γ.ι → ℕ}

/-- A constant that is given by its exponent. -/
theorem const_two_pow (k : ℕ) : PBd Γ fun _ => 2 ^ k := ((two_pow k).add (const 1)).of_le fun _ => by omega

theorem two_pow_size (h : PBd Γ n) : PBd Γ fun i => 2 ^ (n i).size :=
  ((two_pow 1).succ_mul h).of_le fun i => (n i).two_pow_size_le.trans (by omega)

theorem roundsAt (h : PBd Γ n) (a : ℕ × ℕ) : PBd Γ fun i => Machine.roundsAt a (n i) :=
  (const_two_pow a.1).mul ((h.add (const 2)).pow a.2)

/-- The rounds at the level `L` exceed what is polynomial in `L`. -/
theorem exists_roundsAt (h : PBd Γ n) : ∃ᵈ a : ℕ × ℕ, ∀ i, n i ≤ Machine.roundsAt a (Γ.sz i) :=
  h.exists_lt.imp fun _ lt i => (lt i).le.trans (by unfold Machine.roundsAt; gcongr; omega)

/-- A bound in a number of words, as a power of the number of their bits. -/
theorem exists_le_bits (h : PBd Γ n) : ∃ᵈ c : ℕ, ∀ i, 1 ≤ Γ.sz i → n i ≤ (64 * Γ.sz i) ^ c :=
  have ⟨e, h⟩ := h.exists_each fun a => (a.1 + a.2) / 6 + 1 + a.2
  ⟨e, fun i pos => have ⟨a, le, h⟩ := h i
    h.le.trans <| (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)).trans <|
      (Machine.roundsAt_le_bits a (Nat.le_mul_of_pos_right 64 pos)).trans (Nat.pow_le_pow_right (by omega) le)⟩

end PBd

end QL
