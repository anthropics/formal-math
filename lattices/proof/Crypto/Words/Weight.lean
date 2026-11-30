/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations
public import Crypto.Util.NatBits
import Mathlib.Data.Nat.Size

/-! # The weight of an address: `wt` words, `awt` beyond the first -/

namespace Crypto

public theorem add_le_two_pow {a b k : ℕ} (h : b ≤ 2 ^ k) : a + b ≤ 2 ^ (a + k + 1) := by
  have : a ≤ 2 ^ (a + k) := a.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  have : b ≤ 2 ^ (a + k) := h.trans (Nat.pow_le_pow_right two_pos (by omega))
  omega

namespace Prog

/-- The words of a number beyond the first (0 below 2⁶⁴). -/
@[expose] public def awt (a : ℕ) : ℕ := wt a - 1

variable {a k : ℕ}

public theorem wt_eq_log2 (a : ℕ) : wt a = a.log2 / 64 + 1 := by simp only [wt, bitLen, words, wordBits]; omega

/-- A natural weighs at most `k` words exactly when it has at most `64 k` bits and `k` is not 0. -/
public theorem wt_le_iff : wt a ≤ k ↔ 0 < k ∧ a < 2 ^ (64 * k) := by
  have := log2_eq_size_sub_one a
  rw [← Nat.size_le, wt_eq_log2]; omega

public theorem one_le_wt (a : ℕ) : 1 ≤ wt a := (wt_le_iff.1 le_rfl).1

/-- A natural of `k` words, not zero, weighs at most `k` words. -/
public theorem wt_le_of_lt_pow (ha : a ≠ 0) (h : a < 2 ^ (64 * k)) : wt a ≤ k :=
  wt_le_iff.2 ⟨Nat.pos_of_ne_zero (by rintro rfl; omega), h⟩

/-- Adding a word adds at most one to the weight. -/
public theorem wt_add_le_succ (a : ℕ) {w : ℕ} (hw : w < 2 ^ 64) : wt (a + w) ≤ wt a + 1 := by
  obtain ⟨pos, lt⟩ := wt_le_iff.1 (le_refl (wt a))
  have := Nat.pow_le_pow_right Nat.two_pos (show 64 ≤ 64 * wt a by omega)
  exact wt_le_iff.2 ⟨Nat.succ_pos _, by rw [Nat.mul_succ, Nat.pow_add]; omega⟩

public theorem wt_add_le (a b : ℕ) : wt (a + b) ≤ a + wt b := by
  induction a with
  | zero => simp
  | succ a ih =>
    have := wt_add_le_succ (a + b) (w := 1) (by decide)
    rw [Nat.add_right_comm]
    omega

/-- A shift by a word adds at most one to the weight. -/
public theorem wt_mul_le (a : ℕ) : wt (2 ^ 64 * a) ≤ wt a + 1 := by
  refine wt_le_iff.2 ⟨Nat.succ_pos _, ?_⟩
  rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
  exact Nat.mul_lt_mul_of_pos_right (wt_le_iff.1 le_rfl).2 (Nat.two_pow_pos _)

/-- A natural of `k` bits weighs at most `k + 1` words. -/
public theorem wt_le_succ_of_le (h : a ≤ 2 ^ k) : wt a ≤ k + 1 :=
  wt_le_iff.2 ⟨k.succ_pos, h.trans_lt (Nat.pow_lt_pow_right one_lt_two (by omega))⟩

/-- A natural weighs at most itself plus one. -/
public theorem wt_le_succ (a : ℕ) : wt a ≤ a + 1 := wt_le_succ_of_le a.lt_two_pow_self.le

public theorem wt_eq (a : ℕ) : wt a = 1 + awt a := (Nat.add_sub_cancel' (one_le_wt a)).symm

/-- Below 2⁶⁴ a natural weighs one word. -/
public theorem wt_eq_one (h : a < 2 ^ 64) : wt a = 1 :=
  (wt_le_iff.2 ⟨Nat.one_pos, h⟩).antisymm (one_le_wt a)

/-- Below 2⁶⁴ an address value has no further word. -/
public theorem awt_eq_zero (h : a < 2 ^ 64) : awt a = 0 := by simp [awt, wt_eq_one h]

@[simp] public theorem awt_one : awt 1 = 0 := awt_eq_zero (by decide)

public theorem wt_mono {a b : ℕ} (h : a ≤ b) : wt a ≤ wt b :=
  wt_le_iff.2 ((wt_le_iff.1 le_rfl).imp_right h.trans_lt)

public theorem awt_mono {m n : ℕ} (h : m ≤ n) : awt m ≤ awt n := Nat.sub_le_sub_right (wt_mono h) 1

/-- `wt_mono` at given numbers; `omega` finds the inequality. -/
public theorem wt_le_wt (a b : ℕ) (h : a ≤ b := by omega) : wt a ≤ wt b := wt_mono h

/-- `awt_mono` at given numbers; `omega` finds the inequality. -/
public theorem awt_le_awt (a b : ℕ) (h : a ≤ b := by omega) : awt a ≤ awt b := awt_mono h

@[simp] public theorem awt_zero : awt 0 = 0 := awt_eq_zero (by decide)

/-- The further words of an address are paid by its multiples of `2^64`. -/
public theorem awt_le_div (a : ℕ) : awt a ≤ a / 2 ^ 64 := by
  refine Nat.sub_le_of_le_add (wt_le_iff.2 ⟨Nat.succ_pos _, ?_⟩)
  have := Nat.mul_le_mul_right (2 ^ 64) ((a / 2 ^ 64).lt_two_pow_self.trans_le
    (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ (by decide : 0 < 64))))
  rw [Nat.mul_succ, Nat.pow_add]; omega

public theorem awt_le_self (a : ℕ) : awt a ≤ a := Nat.sub_le_of_le_add (wt_le_succ a)

end Prog

end Crypto
