/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Crypto.Words.Memory
public import Batteries.Data.BitVec.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.FinEnum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Set.Card
public import Crypto.Util.Omega
public import CryptoDefs.Foundations

/-! # Vectors of words as naturals and as bit strings

Word 0 is the least significant. The conversions take the target width as an argument and cut or extend by zero, so
that no cast appears in statements. -/

namespace Crypto

variable {a b m n : ℕ}

/-- The natural whose digits in base `2 ^ 64` are the words. -/
@[expose] public def natOfWords (x : Fin a → Word) : ℕ := wordsNum (List.ofFn x)

/-- The `b` lowest digits of a natural in base `2 ^ 64`. -/
@[expose] public def wordsOfNat (b v : ℕ) : Fin b → Word := fun j => .ofNat wordBits (v >>> (64 * j : ℕ))

/-- The words as a string of `n` bits, the first word lowest. -/
@[expose] public def bitsOfWords (n : ℕ) (x : Fin a → Word) : BitVec n := wordsBits (List.ofFn x) n

/-- A bit string cut into words, the lowest first. -/
@[expose] public def wordsOfBits (b : ℕ) (x : BitVec n) : Fin b → Word :=
  fun j => x.extractLsb' (64 * j) wordBits

theorem bitsOfWords_eq_ofNat (x : Fin a → Word) : bitsOfWords n x = .ofNat n (natOfWords x) := rfl

@[simp] public theorem wordsOfNat_toNat (v : BitVec n) : wordsOfNat b v.toNat = wordsOfBits b v := rfl

/-! ## Bits -/

public theorem testBit_natOfWords (x : Fin a → Word) (i : ℕ) :
    (natOfWords x).testBit i = if h : i / 64 < a then (x ⟨i / 64, h⟩).getLsbD (i % 64) else false := by
  rw [natOfWords, testBit_wordsNum, List.getElem?_ofFn]; split <;> simp

public theorem testBit_natOfWords_add (x : Fin a → Word) (j : Fin a) {i : ℕ} (hi : i < 64) :
    (natOfWords x).testBit (64 * j + i) = (x j).getLsbD i := by
  simp [testBit_natOfWords, Nat.mul_add_div, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]

@[simp] public theorem getLsbD_wordsOfNat (v : ℕ) (j : Fin b) (i : ℕ) :
    (wordsOfNat b v j).getLsbD i = (decide (i < 64) && v.testBit (64 * j + i)) := by
  simp [wordsOfNat, BitVec.getLsbD_ofNat]

@[simp] public theorem getLsbD_wordsOfBits (v : BitVec n) (j : Fin b) (i : ℕ) :
    (wordsOfBits b v j).getLsbD i = (decide (i < 64) && v.getLsbD (64 * j + i)) := BitVec.getLsbD_extractLsb' ..

@[simp] public theorem getLsbD_bitsOfWords (x : Fin a → Word) (i : ℕ) :
    (bitsOfWords n x).getLsbD i = (decide (i < n) && (natOfWords x).testBit i) := BitVec.getLsbD_ofNat ..

@[simp] public theorem getElem_wordsOfNat (v : ℕ) (j : Fin b) {i : ℕ} (hi : i < 64) :
    (wordsOfNat b v j)[i] = v.testBit (64 * j + i) := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_wordsOfNat, decide_eq_true hi, Bool.true_and]

@[simp] public theorem getElem_wordsOfBits (v : BitVec n) (j : Fin b) {i : ℕ} (hi : i < 64) :
    (wordsOfBits b v j)[i] = v.getLsbD (64 * j + i) := getElem_wordsOfNat _ j hi

@[simp] public theorem getElem_bitsOfWords (x : Fin a → Word) {i : ℕ} (hi : i < n) :
    (bitsOfWords n x)[i] = (natOfWords x).testBit i := by
  rw [← BitVec.getLsbD_eq_getElem, getLsbD_bitsOfWords, decide_eq_true hi, Bool.true_and]

@[simp] public theorem testBit_natOfWords_wordsOfNat (v i : ℕ) :
    (natOfWords (wordsOfNat b v)).testBit i = (decide (i < 64 * b) && v.testBit i) := by
  rw [testBit_natOfWords]; split
  · simp [Nat.mod_lt, Nat.div_add_mod, show i < 64 * b by omega]
  · simp [show ¬i < 64 * b by omega]

@[simp] public theorem testBit_natOfWords_wordsOfBits (v : BitVec n) (i : ℕ) :
    (natOfWords (wordsOfBits b v)).testBit i = (decide (i < 64 * b) && v.getLsbD i) :=
  testBit_natOfWords_wordsOfNat ..

/-- Vectors of words with the same bits are equal. -/
public theorem words_ext {x y : Fin a → Word}
    (h : ∀ (j : Fin a), ∀ i < 64, (x j).getLsbD i = (y j).getLsbD i) : x = y :=
  funext fun j => BitVec.eq_of_getLsbD_eq (h j)

/-! ## Naturals -/

@[simp] public theorem natOfWords_wordsOfNat (v : ℕ) : natOfWords (wordsOfNat b v) = v % 2 ^ (64 * b) :=
  Nat.eq_of_testBit_eq fun i => by simp

@[simp] public theorem wordsOfNat_natOfWords (x : Fin a → Word) : wordsOfNat a (natOfWords x) = x :=
  words_ext fun j i hi => by simp [hi, testBit_natOfWords_add]

public theorem natOfWords_lt (x : Fin a → Word) : natOfWords x < 2 ^ (64 * a) :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by rw [testBit_natOfWords, dite_eq_right (by omega)]

@[simp] public theorem natOfWords_inj {x y : Fin a → Word} : natOfWords x = natOfWords y ↔ x = y :=
  ⟨fun h => by rw [← wordsOfNat_natOfWords x, h, wordsOfNat_natOfWords], congrArg _⟩

@[simp] public theorem wordsOfNat_mod (v : ℕ) : wordsOfNat b (v % 2 ^ (64 * b)) = wordsOfNat b v :=
  natOfWords_inj.1 (by simp)

@[simp] public theorem wordsOfNat_zero : wordsOfNat b 0 = fun _ => 0 := by funext j; simp [wordsOfNat]

@[simp] public theorem natOfWords_zero : natOfWords (fun _ : Fin a => 0#64) = 0 := by
  simpa using natOfWords_wordsOfNat (b := a) 0

/-- The digits and the carry of `v` are determined by their sum. -/
public theorem eq_wordsOfNat {x : Fin a → Word} {c v : ℕ} (h : natOfWords x + 2 ^ (64 * a) * c = v) :
    x = wordsOfNat a v ∧ c = v / 2 ^ (64 * a) := by
  have := natOfWords_lt x
  subst h
  rw [← natOfWords_inj, natOfWords_wordsOfNat, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt this,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt this, Nat.zero_add]
  exact ⟨rfl, rfl⟩

public theorem natOfWords_succ (x : Fin (a + 1) → Word) :
    natOfWords x = (x 0).toNat + 2 ^ 64 * natOfWords fun j => x j.succ := by
  rw [natOfWords, List.ofFn_succ]; rfl

public theorem toNat_wordsOfNat (v : ℕ) (j : Fin b) : (wordsOfNat b v j).toNat = v / 2 ^ (64 * j.1) % 2 ^ 64 := by
  rw [wordsOfNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]

/-- The value of the first `j + 1` words from that of the first `j`. -/
public theorem natOfWords_mod_succ (x : Fin a → Word) (j : Fin a) :
    natOfWords x % 2 ^ (64 * (j.1 + 1)) = natOfWords x % 2 ^ (64 * j.1) + 2 ^ (64 * j.1) * (x j).toNat := by
  rw [Nat.mul_succ, Nat.pow_add, Nat.mod_mul, ← toNat_wordsOfNat, wordsOfNat_natOfWords]

@[simp] public theorem natOfWords_mod (x : Fin a → Word) : natOfWords x % 2 ^ (64 * a) = natOfWords x :=
  Nat.mod_eq_of_lt (natOfWords_lt x)

/-! ## Bit strings -/

@[simp] public theorem bitsOfWords_wordsOfBits (v : BitVec m) (h : min m n ≤ 64 * b) :
    bitsOfWords n (wordsOfBits b v) = v.setWidth n :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    simp only [getLsbD_bitsOfWords, testBit_natOfWords_wordsOfBits]; grind

public theorem natOfWords_wordsOfBits (v : BitVec m) (h : m ≤ 64 * b) : natOfWords (wordsOfBits b v) = v.toNat := by
  rw [← wordsOfNat_toNat, natOfWords_wordsOfNat]
  exact Nat.mod_eq_of_lt (v.isLt.trans_le (Nat.pow_le_pow_right Nat.two_pos h))

@[simp] public theorem wordsOfBits_bitsOfWords (x : Fin a → Word) (h : 64 * a ≤ n) :
    wordsOfBits a (bitsOfWords n x) = x :=
  words_ext fun j i hi => by simp [hi, testBit_natOfWords_add, show 64 * j + i < n by omega]

@[simp] public theorem bitsOfWords_words (v : BitVec n) : bitsOfWords n (wordsOfBits (words n) v) = v := by
  simp [le_words_mul, Nat.mul_comm 64]

@[simp] public theorem setWidth_bitsOfWords (x : Fin a → Word) (h : m ≤ n ∨ 64 * a ≤ n) :
    (bitsOfWords n x).setWidth m = bitsOfWords m x :=
  BitVec.eq_of_getLsbD_eq fun i hi => by
    simp only [BitVec.getLsbD_setWidth, getLsbD_bitsOfWords, testBit_natOfWords]; grind

@[simp] public theorem wordsOfBits_cast (h : m = n) (v : BitVec m) : wordsOfBits b (v.cast h) = wordsOfBits b v := by
  subst h; rfl

@[simp] public theorem cast_bitsOfWords (h : m = n) (x : Fin a → Word) :
    (bitsOfWords m x).cast h = bitsOfWords n x := by
  subst h; rfl

@[simp] public theorem bitsOfWords_zero : bitsOfWords n (fun _ : Fin a => 0#64) = 0 := by
  simp [bitsOfWords_eq_ofNat]

@[simp] public theorem ofFn_wordsOfBits (v : BitVec n) : List.ofFn (wordsOfBits (words n) v) = toWords v :=
  List.ext_getElem (by simp) fun i _ _ => by simp [wordsOfBits, toWords]

public theorem ofFn_words (y : BitVec (64 * a)) : List.ofFn (wordsOfBits a y) = toWords y :=
  (congrArg (fun k => List.ofFn (wordsOfBits k y)) (words_mul a)).symm.trans (ofFn_wordsOfBits y)

end Crypto
