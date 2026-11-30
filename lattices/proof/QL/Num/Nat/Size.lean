/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tactic.Num.Basic
import Mathlib.Data.Nat.Size
import Crypto.Util.NatBits
public import CryptoDefs.Blocks

/-! # The number of binary digits, rounded logarithms -/

public section

namespace Nat

variable {a b n : ℕ}

/-! ## The least power above a number -/

theorem pow_clog_succ_le_mul (hb : 1 < b) (hn : 0 < n) : b ^ clog b (n + 1) ≤ b * n := by
  rw [← succ_pred_eq_of_pos (clog_pos hb (succ_lt_succ hn)), Nat.pow_succ']
  exact Nat.mul_le_mul_left b (le_of_lt_succ (pow_pred_clog_lt_self hb (succ_lt_succ hn)))

theorem pow_clog_lt_mul (hb : 1 < b) (hn : 0 < n) : b ^ clog b n < b * n := by
  obtain _ | _ | n := n
  · omega
  · simpa
  · exact (pow_clog_succ_le_mul hb n.succ_pos).trans_lt (by gcongr; omega)

theorem pow_clog_le_mul_succ (b n : ℕ) : b ^ clog b n ≤ b * n + 1 := by
  obtain small | hb := le_or_gt b 1
  · simp [clog_of_left_le_one small]
  obtain rfl | hn := n.eq_zero_or_pos
  · simp
  · exact (pow_clog_lt_mul hb hn).le.trans (le_succ _)

/-! ## `size` -/

theorem size_eq_clog (n : ℕ) : n.size = clog 2 (n + 1) :=
  eq_of_forall_ge_iff fun _ => size_le.trans (clog_le_iff_le_pow one_lt_two).symm

theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

theorem size_le_succ (h : n ≤ 2 ^ b) : n.size ≤ b + 1 := size_le.2 (h.trans_lt (Nat.pow_lt_pow_succ one_lt_two))

theorem two_pow_size_le_two_mul (pos : 0 < n) : 2 ^ n.size ≤ 2 * n :=
  n.size_eq_clog ▸ pow_clog_succ_le_mul one_lt_two pos

theorem two_pow_size_le (n : ℕ) : 2 ^ n.size ≤ 2 * n + 1 := by
  obtain rfl | pos := n.eq_zero_or_pos
  exacts [le_rfl, (two_pow_size_le_two_mul pos).trans (le_succ _)]

theorem size_add_le (m n : ℕ) : (m + n).size ≤ max m.size n.size + 1 := by
  have := Nat.size_le.1 (le_max_left m.size n.size); have := Nat.size_le.1 (le_max_right m.size n.size)
  rw [Nat.size_le, pow_succ]; omega

theorem size_mul_le (m n : ℕ) : (m * n).size ≤ m.size + n.size :=
  Nat.size_le.2 (pow_add 2 _ _ ▸ Nat.mul_lt_mul'' m.lt_size_self n.lt_size_self)

theorem size_pow_le (m n : ℕ) : (m ^ n).size ≤ n * m.size + 1 :=
  size_le_succ ((Nat.pow_le_pow_left m.lt_size_self.le n).trans_eq (pow_mul' ..).symm)

theorem size_div_two (h : n ≠ 0) : (n / 2).size + 1 = n.size := by
  have := Nat.size_bit (b := n.bodd) (n := n.div2) (by rwa [Nat.bit_bodd_div2])
  rwa [Nat.bit_bodd_div2, Nat.div2_val, eq_comm] at this

theorem size_lt_of_two_mul_le (pos : 0 < b) (h : 2 * a ≤ b) : a.size < b.size :=
  (size_le_size (show a ≤ b / 2 by omega)).trans_lt (size_div_two pos.ne' ▸ lt_succ_self _)

/-! ## `log` and `clog` -/

theorem clog_le_size (b n : ℕ) : clog b n ≤ n.size := by
  rcases le_or_gt b 1 with h | h
  · simp [Nat.clog_of_left_le_one h]
  · exact Nat.clog_le_of_le_pow (n.lt_size_self.le.trans (Nat.pow_le_pow_left h _))

theorem log_le_size (b n : ℕ) : log b n ≤ n.size := (Nat.log_le_clog b n).trans (clog_le_size b n)

theorem clog_le_self (b n : ℕ) : clog b n ≤ n := (clog_le_size b n).trans (size_le_self n)

attribute [num size] size_le_self
attribute [num clog] clog_pos clog_le_self
attribute [num log] log_le_self

/-! ## `log2` -/

@[gcongr] theorem log2_mono (h : a ≤ b) : a.log2 ≤ b.log2 := by
  simpa only [Nat.log2_eq_log_two] using Nat.log_mono_right h

theorem log2_le_of_le_two_pow (h : a ≤ 2 ^ n) : a.log2 ≤ n := (log2_mono h).trans_eq log2_two_pow

theorem log2_le_add {j : ℕ} (h : a ≤ j * (n + 1)) : a.log2 ≤ j.size + (n.log2 + 1) :=
  log2_le_of_le_two_pow (pow_add 2 j.size _ ▸ h.trans (Nat.mul_le_mul j.lt_size_self.le lt_log2_self))

theorem log2_le_succ (h : a ≤ 2 * (n + 1)) : a.log2 ≤ n.log2 + 2 :=
  log2_le_of_le_two_pow (h.trans (by rw [pow_succ']; exact Nat.mul_le_mul_left 2 lt_log2_self))

theorem two_pow_log2_succ_le : 2 ^ ((n + 1).log2 + 1) ≤ 2 * (n + 1) :=
  (pow_succ' ..).le.trans (Nat.mul_le_mul_left _ (log2_self_le n.succ_ne_zero))

/-! ## Casts -/

variable {K : Type*} [Semiring K] [PartialOrder K] [IsStrictOrderedRing K]

theorem cast_le_two_pow_size (n : ℕ) : (n : K) ≤ 2 ^ n.size := mod_cast n.lt_size_self.le

theorem cast_le_two_pow_clog (n : ℕ) : (n : K) ≤ 2 ^ clog 2 n := mod_cast le_pow_clog one_lt_two n

end Nat

/-! ## The length `bitLen`: at least one digit -/

namespace Crypto

theorem bitLen_eq_max (n : ℕ) : bitLen n = max 1 n.size := by
  rw [bitLen, log2_eq_size_sub_one]
  omega

theorem lt_two_pow_bitLen (n : ℕ) : n < 2 ^ bitLen n := Nat.lt_log2_self

end Crypto
