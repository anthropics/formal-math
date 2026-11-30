/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Log
public import QL.Tactic.Small
import Mathlib.Tactic.Linarith

/-! # Recurrences for integer roots, logarithms, quotients and powers -/

public section

namespace Nat

theorem sqrt_rec (m : ℕ) :
    m.sqrt = 2 * (m / 4).sqrt + if (2 * (m / 4).sqrt + 1) * (2 * (m / 4).sqrt + 1) ≤ m then 1 else 0 := by
  have h := Nat.sqrt_le (m / 4)
  have h' := Nat.lt_succ_sqrt (m / 4)
  have := Nat.div_add_mod m 4
  have := Nat.mod_lt m (show 0 < 4 by omega)
  symm
  rw [Nat.eq_sqrt]
  generalize (m / 4).sqrt = s at *
  simp only [Nat.succ_eq_add_one] at h'
  split_ifs with c <;> constructor <;> nlinarith [Nat.zero_le (m % 4)]

theorem log_rec (b n : ℕ) : Nat.log b n = if 1 < b ∧ b ≤ n then Nat.log b (n / b) + 1 else 0 := by
  split_ifs with c
  · exact Nat.log_of_one_lt_of_le c.1 c.2
  · exact Nat.log_eq_zero_iff.2 (by omega)

theorem clog_eq_log_pred (b n : ℕ) : Nat.clog b n = if 1 < b ∧ 1 < n then Nat.log b (n - 1) + 1 else 0 := by
  split_ifs with c
  · refine le_antisymm ((Nat.clog_le_iff_le_pow c.1).2 ?_) ((Nat.lt_clog_iff_pow_lt c.1).2 ?_)
    · have := Nat.lt_pow_succ_log_self c.1 (n - 1)
      simp only [Nat.succ_eq_add_one] at this
      omega
    · have := Nat.pow_log_le_self b (show n - 1 ≠ 0 by omega); omega
  · rcases le_or_gt b 1 with h | h
    · exact Nat.clog_of_left_le_one h n
    · exact Nat.clog_of_right_le_one (by omega) b

/-- One more binary digit of `r`, from the top. -/
theorem div_two_pow_eq (r e : ℕ) : r / 2 ^ e =
    if (2 * (r / 2 ^ (e + 1)) + 1) * 2 ^ e ≤ r then 2 * (r / 2 ^ (e + 1)) + 1 else 2 * (r / 2 ^ (e + 1)) := by
  simp only [← Nat.le_div_iff_mul_le (Nat.two_pow_pos e), pow_succ, ← Nat.div_div_eq_div_mul]
  split_ifs <;> omega

end Nat

/-- Square and multiply. -/
theorem pow_eq_mul_self_of_half {M : Type*} [Monoid M] (x : M) (m : ℕ) :
    x ^ m = if m % 2 = 1 then x ^ (m / 2) * x ^ (m / 2) * x else x ^ (m / 2) * x ^ (m / 2) := by
  conv_lhs => rw [← Nat.div_add_mod m 2]
  obtain h | h := Nat.mod_two_eq_zero_or_one m <;> simp [h, pow_add, two_mul]
