/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Nat.Size
import Mathlib.Data.Nat.Size

/-! # Polynomial against exponential growth, for natural numbers -/

public section

namespace Nat

variable {a b n : ℕ}

/-- The bound persists from `N` on, if one step costs at most the factor `b`. -/
theorem mul_add_pow_le_pow_of_base {c s k N : ℕ} (h : N ≤ n) (base : c * (N + s) ^ k ≤ b ^ N := by norm_num)
    (step : (N + s + 1) ^ k ≤ b * (N + s) ^ k := by norm_num) : c * (n + s) ^ k ≤ b ^ n := by
  have pos : 0 < (N + s) ^ k := Nat.pos_of_mul_pos_left ((pow_pos (succ_pos _) k).trans_le step)
  induction n, h using Nat.le_induction with
  | base => exact base
  | succ n h ih =>
    have next : (n + 1 + s) ^ k ≤ b * (n + s) ^ k := Nat.le_of_mul_le_mul_right (c := (N + s) ^ k) (hc := pos) <|
      calc (n + 1 + s) ^ k * (N + s) ^ k ≤ (n + s) ^ k * (N + s + 1) ^ k := by
            rw [← Nat.mul_pow, ← Nat.mul_pow]
            exact Nat.pow_le_pow_left (by nlinarith) k
        _ ≤ (n + s) ^ k * (b * (N + s) ^ k) := Nat.mul_le_mul_left _ step
        _ = _ := by ring
    calc c * (n + 1 + s) ^ k ≤ b * (c * (n + s) ^ k) := (Nat.mul_le_mul_left c next).trans_eq (by ring)
      _ ≤ b ^ (n + 1) := by rw [Nat.pow_succ']; gcongr

@[inherit_doc mul_add_pow_le_pow_of_base]
theorem mul_pow_le_pow_of_base {c k N : ℕ} (h : N ≤ n) (base : c * N ^ k ≤ b ^ N := by norm_num)
    (step : (N + 1) ^ k ≤ b * N ^ k := by norm_num) : c * n ^ k ≤ b ^ n :=
  mul_add_pow_le_pow_of_base (s := 0) h base step

/-- The `e`-th root of `2^n`, rounded down in the exponent. -/
theorem pow_le_mul_two_pow_of_le {c e : ℕ} (h : a ≤ c * 2 ^ (n / e)) : a ^ e ≤ c ^ e * 2 ^ n :=
  calc a ^ e ≤ (c * 2 ^ (n / e)) ^ e := Nat.pow_le_pow_left h e
    _ = c ^ e * 2 ^ (n / e * e) := by rw [mul_pow, ← pow_mul]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self ..))

theorem succ_pow_le_mul_two_pow (n e : ℕ) : (n + 1) ^ e ≤ e ^ e * 2 ^ n := by
  obtain rfl | pos := e.eq_zero_or_pos
  · simpa using Nat.one_le_two_pow
  · exact pow_le_mul_two_pow_of_le ((lt_mul_div_succ n pos).trans_le (Nat.mul_le_mul_left _ Nat.lt_two_pow_self))

variable {K : Type*} [Semiring K] [PartialOrder K] [IsStrictOrderedRing K]

@[num HPow.hPow] theorem cast_add_one_le_two_pow (n : ℕ) : (n + 1 : K) ≤ 2 ^ n := mod_cast Nat.lt_two_pow_self

@[bound] theorem cast_le_two_pow (n : ℕ) : (n : K) ≤ 2 ^ n := mod_cast Nat.lt_two_pow_self.le

theorem two_mul_cast_le_two_pow (h : 1 ≤ n) : (2 * n : K) ≤ 2 ^ n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h
  have : 2 * (n + 1) ≤ 2 ^ (n + 1) := by have := @Nat.lt_two_pow_self n; omega
  exact_mod_cast this

end Nat
