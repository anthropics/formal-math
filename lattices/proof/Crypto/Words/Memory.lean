/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Words.WriteAt
import Mathlib.Data.List.GetD

/-! # Bit strings as lists of words: `words`, `toWords`, `wordsBits`, `readBits` -/

namespace Crypto

/-! ## Word counts -/

/-- Reduction modulo the word modulus, as a literal: `simp` then finishes `(7 : Word).toNat = 7`. -/
@[simp] public theorem mod_two_pow_wordBits (n : ℕ) : n % 2 ^ wordBits = n % 2 ^ 64 := rfl

@[simp] public theorem length_toWords {n : ℕ} (x : BitVec n) : (toWords x).length = words n := by simp [toWords]

@[simp] public theorem length_readWords (f : ℕ → Word) (v n : ℕ) : (readWords f v n).length = n := by simp [readWords]

@[simp] public theorem words_zero : words 0 = 0 := rfl

/-- `words n` spelled out, for arithmetic. -/
public theorem words_eq (n : ℕ) : words n = (n + 63) / 64 := rfl

/-- `words n` words hold `n` bits. -/
public theorem le_words_mul (n : ℕ) : n ≤ words n * 64 := by rw [words_eq]; omega

/-- At most one word per bit. -/
public theorem words_le (n : ℕ) : words n ≤ n := by rw [words_eq]; omega

/-- More bits take no fewer words. -/
public theorem words_mono {a b : ℕ} (h : a ≤ b) : words a ≤ words b := by simp only [words, wordBits]; omega

/-- A whole number of words' worth of bits is that many words. -/
public theorem words_mul (L : ℕ) : words (64 * L) = L := by simp only [words, wordBits]; omega

/-! ## Bits -/

@[simp] theorem wordsNum_nil : wordsNum [] = 0 := rfl

@[simp] theorem wordsNum_cons (w : Word) (ws : List Word) :
    wordsNum (w :: ws) = w.toNat + 2 ^ wordBits * wordsNum ws := rfl

/-- `l` words spell a number below `2 ^ (64 l)`. -/
public theorem wordsNum_lt : (ws : List Word) → wordsNum ws < 2 ^ (64 * ws.length)
  | [] => Nat.one_pos
  | w :: ws => by
    have := Nat.mul_le_mul_left (2 ^ 64) (Nat.succ_le_of_lt (wordsNum_lt ws)); have := w.isLt
    rw [wordsNum, List.length_cons, Nat.mul_succ, Nat.add_comm _ 64, Nat.pow_add]
    rw [Nat.mul_succ] at *; simp only [wordBits] at *; omega

public theorem wordsNum_append_single (l : List Word) (w : Word) :
    wordsNum (l ++ [w]) = wordsNum l + 2 ^ (64 * l.length) * w.toNat := by
  induction l with
  | nil => simp [wordsNum]
  | cons v l ih => simp only [List.cons_append, wordsNum, ih, List.length_cons]; ring

theorem wordsNum_range (x : ℕ) (k : ℕ) :
    wordsNum ((List.range k).map fun i => BitVec.ofNat wordBits (x / 2 ^ (64 * i))) = x % 2 ^ (64 * k) := by
  induction k with
  | zero => simp only [List.range_zero, List.map_nil, wordsNum, Nat.mul_zero, Nat.pow_zero, Nat.mod_one]
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, wordsNum_append_single, ih, List.length_map,
      List.length_range, BitVec.toNat_ofNat, Nat.mul_succ, Nat.pow_add, Nat.mod_mul, Nat.add_comm]

/-- The words of `x` spell `x`. -/
public theorem wordsNum_toWords {n : ℕ} (x : BitVec n) : wordsNum (toWords x) = x.toNat := by
  have h : toWords x = (List.range (words n)).map fun i => BitVec.ofNat wordBits (x.toNat / 2 ^ (64 * i)) :=
    List.map_congr_left fun i _ => by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [h, wordsNum_range, Nat.mod_eq_of_lt]
  exact x.isLt.trans_le (Nat.pow_le_pow_right (by grind) (by simp only [words, wordBits]; grind))

/-- Without the lowest words the number is no larger. -/
public theorem wordsNum_drop_le (ws : List Word) (i : ℕ) : wordsNum (ws.drop i) ≤ wordsNum ws := by
  induction ws generalizing i with
  | nil => simp
  | cons w ws ih => cases i; exacts [le_rfl, (ih _).trans (by simp only [wordsNum, wordBits]; omega)]

/-- Bit `i` of the number words spell is bit `i % 64` of word `i / 64`. -/
public theorem testBit_wordsNum (ws : List Word) (i : ℕ) :
    (wordsNum ws).testBit i = ((ws[i / 64]?).getD 0).getLsbD (i % 64) := by
  induction ws generalizing i with
  | nil => simp [wordsNum]
  | cons w ws ih =>
    rw [wordsNum, Nat.add_comm, Nat.testBit_two_pow_mul_add _ w.isLt]
    by_cases hi : i < 64
    · rw [ite_eq_left hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]; simp [BitVec.testBit_toNat]
    · rw [ite_eq_right hi, ih, show i / 64 = (i - 64) / 64 + 1 by omega,
        show i % 64 = (i - 64) % 64 by omega]
      simp

/-- Bit `i` of words read as `n` bits: within `n`, word `i / 64`'s bit `i % 64`. -/
public theorem getLsbD_wordsBits (ws : List Word) (n i : ℕ) :
    (wordsBits ws n).getLsbD i = (decide (i < n) && ((ws[i / 64]?).getD 0).getLsbD (i % 64)) := by
  rw [wordsBits, BitVec.getLsbD_ofNat, testBit_wordsNum]

/-- Bit `i` of a read is bit `i % 64` of memory word `v + i / 64`. -/
public theorem getLsbD_readBits (M : ℕ → Word) (v n i : ℕ) (hi : i < n) :
    (readBits M v n).getLsbD i = (M (v + i / 64)).getLsbD (i % 64) := by
  rw [readBits, getLsbD_wordsBits, decide_eq_true hi, Bool.true_and]
  have : i / 64 < words n := by simp only [words, wordBits]; grind
  simp [readWords, this]

public theorem cast_readBits {m n : ℕ} (h : m = n) (f : ℕ → Word) (v : ℕ) :
    (readBits f v m).cast h = readBits f v n := by
  subst h; rfl

public theorem toWords_single (x : Word) : toWords x = [x] := by simp [toWords, words, wordBits]

public theorem readWords_add (f : ℕ → Word) (v m n : ℕ) :
    readWords f v (m + n) = readWords f v m ++ readWords f (v + m) n := by
  simp [readWords, List.range_add, Nat.add_assoc]

public theorem toWords_cast {m n : ℕ} (h : m = n) (x : BitVec m) : toWords (x.cast h) = toWords x := by subst h; rfl

/-- Word `i` of `toWords x`: bits `[64 i, 64 i + 64)` of `x`. -/
public theorem getElem_toWords {n : ℕ} (x : BitVec n) (i : ℕ) (h : i < (toWords x).length) :
    (toWords x)[i] = x.extractLsb' (64 * i) 64 := by
  simp [toWords]

/-- A word list read back bit by bit, past its end as zeros, is the word it lists. -/
public theorem getLsbD_getD_toWords {W : ℕ} (y : BitVec W) (P : ℕ) :
    ((toWords y).getD (P / 64) 0).getLsbD (P % 64) = y.getLsbD P := by
  have h := testBit_wordsNum (toWords y) P
  rw [wordsNum_toWords, BitVec.testBit_toNat, ← List.getD_eq_getElem?_getD] at h
  exact h.symm

public theorem length_toWords_mul {m : ℕ} (x : BitVec (64 * m)) : (toWords x).length = m :=
  (length_toWords x).trans (words_mul m)

public theorem wordsBits_toWords_eq {n : ℕ} (v : BitVec n) (m : ℕ) : wordsBits (toWords v) m = v.setWidth m := by
  rw [wordsBits, wordsNum_toWords, BitVec.ofNat_toNat]

/-- Words read back at their own width are the bits they were made from. -/
public theorem wordsBits_toWords {n : ℕ} (v : BitVec n) : wordsBits (toWords v) n = v := by
  rw [wordsBits_toWords_eq, BitVec.setWidth_eq]

/-- Word `q` of words read as `n` bits is the list's word `q`, when inside `n` or past the list. -/
public theorem extractLsb'_wordsBits (ws : List Word) (n q : ℕ) (h : 64 * (q + 1) ≤ n ∨ ws.length ≤ q) :
    (wordsBits ws n).extractLsb' (64 * q) 64 = ws.getD q 0 := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  change j < 64 at hj
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, getLsbD_wordsBits,
    List.getD_eq_getElem?_getD, show (64 * q + j) / 64 = q by omega, show (64 * q + j) % 64 = j by omega]
  rcases h with h | h
  · rw [decide_eq_true (by omega), Bool.true_and]
  · rw [List.getElem?_eq_none h, Option.getD_none]; simp

/-- A guest's result, copied as bits, is its words. -/
public theorem Prog.toWords_readBits_words (f : ℕ → Word) (v n : ℕ) :
    toWords (readBits f v (64 * n)) = readWords f v n := by
  refine List.ext_getElem (by simp [words_mul]) fun i _ hi => ?_
  have lt : i < n := by simpa using hi
  rw [getElem_toWords, readBits, words_mul, extractLsb'_wordsBits _ _ _ (.inl (by omega)),
    List.getD_eq_getElem _ _ hi]

/-- One word read as one bit is its low bit. -/
public theorem readBits_one (f : ℕ → Word) (v : ℕ) : readBits f v 1 = BitVec.ofBool ((f v).getLsbD 0) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain rfl : i = 0 := by omega
  rw [getLsbD_readBits _ _ _ _ (by omega)]; simp

/-- A whole word read at a word address is that word. -/
public theorem readBits_word (f : ℕ → Word) (v : ℕ) : readBits f v wordBits = f v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_readBits _ _ _ _ hi, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.add_zero]

/-- The words of a read from word `k` on. -/
public theorem extractLsb'_readBits_high (M : ℕ → Word) (v k n l : ℕ) (h : 64 * k + l ≤ n) :
    (readBits M v n).extractLsb' (64 * k) l = readBits M (v + k) l := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_extractLsb', decide_eq_true hj, Bool.true_and, getLsbD_readBits _ _ _ _ (by omega),
    getLsbD_readBits _ _ _ _ hj, show (64 * k + j) / 64 = k + j / 64 by omega, show (64 * k + j) % 64 = j % 64 by omega,
    Nat.add_assoc]

/-! ## Reads over writes -/

/-- Reading back words just written. -/
public theorem readWords_writeAt (f : ℕ → Word) (d : ℕ) (ws : List Word) :
    readWords (writeAt f d ws) d ws.length = ws := by
  refine List.ext_getElem (by simp [readWords]) fun i h₁ h₂ => ?_
  simp only [readWords, List.getElem_map, List.getElem_range, writeAt, Nat.le_add_right, ite_true,
    Nat.add_sub_cancel_left, List.getElem?_eq_getElem h₂, Option.getD_some]

/-- Reading back bits just written as words. -/
public theorem readBits_writeAt {n : ℕ} (f : ℕ → Word) (d : ℕ) (x : BitVec n) :
    readBits (writeAt f d (toWords x)) d n = x := by
  rw [readBits, ← length_toWords x, readWords_writeAt, wordsBits_toWords]

end Crypto
