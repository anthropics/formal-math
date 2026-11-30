/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tactic.Num.Basic

/-! # Powers of one half -/

public section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x y z : K} {a b c k l : ℕ}

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem half_pow_eq (k : ℕ) : (2⁻¹ : K) ^ k = 1 / 2 ^ k := by rw [inv_pow, one_div]

theorem half_pow_succ_add (k : ℕ) : (2⁻¹ : K) ^ (k + 1) + 2⁻¹ ^ (k + 1) = 2⁻¹ ^ k := by ring

theorem half_pow_add (k l : ℕ) : (2⁻¹ : K) ^ (k + l) * 2 ^ l = 2⁻¹ ^ k := by
  rw [pow_add, mul_assoc, ← mul_pow]; simp

@[bound] theorem half_pow_le (h : k ≤ l) : (2⁻¹ : K) ^ l ≤ 2⁻¹ ^ k :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

@[bound] theorem half_pow_le_one (k : ℕ) : (2⁻¹ : K) ^ k ≤ 1 := (half_pow_le k.zero_le).trans_eq (pow_zero _)

theorem mul_half_pow_le (hx : x ≤ 2 ^ a) (h : a + c ≤ b) : x * 2⁻¹ ^ b ≤ 2⁻¹ ^ c :=
  calc _ ≤ (2 : K) ^ a * 2⁻¹ ^ (c + a) := by gcongr ?_ * ?_; exact half_pow_le (by omega)
    _ = _ := by rw [mul_comm, half_pow_add]

/-- Two errors of `2^(-k-1)` add up to `2^(-k)`. -/
theorem abs_sub_le_half_pow (h : |x - y| ≤ 2⁻¹ ^ (k + 1)) (h' : |y - z| ≤ 2⁻¹ ^ (k + 1)) : |x - z| ≤ 2⁻¹ ^ k :=
  (abs_sub_le ..).trans ((add_le_add h h').trans_eq (half_pow_succ_add k))

theorem inv_pow_succ_le_half (h : 2 ≤ x) (n : ℕ) : (x ^ (n + 1))⁻¹ ≤ 2⁻¹ :=
  inv_anti₀ two_pos (h.trans (le_self_pow₀ (by linarith) n.succ_ne_zero))
