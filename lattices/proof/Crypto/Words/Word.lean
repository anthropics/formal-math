/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations

/-! # Machine words: bits as words, masks, carries -/

namespace Crypto

/-- The 0/1 word of a bit. -/
@[expose] public def bitW (b : Bool) : Word := if b then 1 else 0

@[simp] public theorem bitW_true : bitW true = 1 := rfl
@[simp] public theorem bitW_false : bitW false = 0 := rfl

@[simp] public theorem bitW_inj {p q : Bool} : bitW p = bitW q ↔ p = q := by cases p <;> cases q <;> decide

@[simp] public theorem bitW_and (p q : Bool) : bitW p &&& bitW q = bitW (p && q) := by cases p <;> cases q <;> rfl

@[simp] public theorem bitW_or (p q : Bool) : bitW p ||| bitW q = bitW (p || q) := by cases p <;> cases q <;> rfl

@[simp] public theorem bitW_xor (p q : Bool) : bitW p ^^^ bitW q = bitW (p ^^ q) := by cases p <;> cases q <;> rfl

@[simp] public theorem bitW_eq_zero {p : Bool} : bitW p = 0#64 ↔ p = false := by cases p <;> decide

/-- Shifting bit `i` down and masking with 1 reads it as a word. -/
public theorem shiftRight_and_one (x : Word) (i : ℕ) : (x >>> i) &&& 1 = bitW (x.getLsbD i) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
  by_cases hk0 : k = 0
  · subst hk0; simp only [Nat.add_zero]; cases x.getLsbD i <;> simp
  · have : (1 : Word).getLsbD k = false := by simp [BitVec.getLsbD_one]; omega
    rw [this, Bool.and_false]; cases x.getLsbD i <;> simp [bitW, BitVec.getLsbD_one, hk0]

/-- A word masked with 1 is nonzero exactly when its bit 0 is set. -/
public theorem and_one_ne_zero_iff (x : Word) : x &&& 1 ≠ 0 ↔ x.getLsbD 0 = true := by
  have h := shiftRight_and_one x 0
  rw [BitVec.ushiftRight_zero] at h
  rw [h]; cases x.getLsbD 0 <;> simp

/-! ## Masks -/

/-- Masking to `W` bits reduces mod `2^W` (any `W`: from 64 on the mask is all ones). -/
public theorem toNat_and_mask (x : Word) (W : ℕ) : (x &&& BitVec.ofNat 64 (2 ^ W - 1)).toNat = x.toNat % 2 ^ W := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [BitVec.testBit_toNat, BitVec.getLsbD_and, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow,
    Nat.testBit_two_pow_sub_one]
  grind

/-- A zero-extension's words are the word's own (both are zero past its width). -/
public theorem extractLsb'_setWidth_word {m m' : ℕ} (x : BitVec m) (h : m ≤ m') (q : ℕ) :
    (x.setWidth m').extractLsb' (64 * q) 64 = x.extractLsb' (64 * q) 64 := by
  refine BitVec.eq_of_getLsbD_eq fun j hj => ?_
  change j < 64 at hj
  simp only [BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and, BitVec.getLsbD_setWidth]
  by_cases hm : 64 * q + j < m'
  · rw [decide_eq_true hm, Bool.true_and]
  · rw [decide_eq_false hm, Bool.false_and, BitVec.getLsbD_of_ge _ _ (by omega)]

/-! ## Carries -/

variable (x y : Word)

/-- The carry of a sum is read off by comparing the sum with a summand. -/
theorem toNat_add_carry :
    (x + y).toNat + 2 ^ 64 * (bitW ((x + y).ult y)).toNat = x.toNat + y.toNat := by
  have := x.isLt; have := y.isLt
  rw [bitW, BitVec.ult, BitVec.toNat_add]; unfold wordBits at *; simp only [decide_eq_true_eq]; split <;> simp <;> omega

/-- One digit of an addition with carry. -/
public theorem add_step (c : Word) : ((x + y + c).toNat : ℤ) +
    2 ^ 64 * (bitW ((x + y).ult y) + bitW ((x + y + c).ult c)).toNat =
      x.toNat + y.toNat + c.toNat := by
  have := toNat_add_carry x y; have := toNat_add_carry (x + y) c
  generalize x + y + c = u at *; generalize x + y = t at *; unfold wordBits bitW at *
  split_ifs at * <;> simp at * <;> omega

end Crypto
