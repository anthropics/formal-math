/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Totient
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Field
public import QL.Tactic.Small

/-! # Euler's totient function -/

public section

namespace Nat

/-- The function `m / φ(m)²` equals `p ^ (2 - j) / (p - 1)²` at `p ^ j`. -/
private theorem div_totient_sq_prime_pow {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    ((p ^ j : ℕ) : ℝ) / φ (p ^ j) ^ 2 = (p : ℝ) ^ (2 - j : ℤ) / (p - 1) ^ 2 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have two_le : (2 : ℝ) ≤ p := mod_cast hp.two_le
  have pred_ne : (p : ℝ) - 1 ≠ 0 := by linarith
  rw [totient_prime_pow_succ hp, zpow_sub₀ (by positivity), zpow_natCast]
  push_cast [Nat.cast_pred hp.pos]
  field

/-- This value is `2` at `2` and at most `1` at every other prime power. -/
private theorem div_totient_sq_le {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    ((p ^ j : ℕ) : ℝ) / φ (p ^ j) ^ 2 ≤ if p ^ j = 2 then 2 else 1 := by
  split_ifs with eq_two
  · rw [eq_two]; norm_num
  have two_le : (2 : ℝ) ≤ p := mod_cast hp.two_le
  rw [div_totient_sq_prime_pow hp hj, div_le_one (pow_pos (by linarith) 2)]
  obtain rfl | two_lt := hp.two_le.eq_or_lt
  · have j_ne : j ≠ 1 := by rintro rfl; simp at eq_two
    calc ((2 : ℕ) : ℝ) ^ (2 - j : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
      _ = ((2 : ℕ) - 1) ^ 2 := by norm_num
  · have three_le : (3 : ℝ) ≤ p := mod_cast two_lt
    calc (p : ℝ) ^ (2 - j : ℤ) ≤ p ^ (1 : ℤ) := zpow_le_zpow_right₀ (by linarith) (by omega)
      _ = p := zpow_one _
      _ ≤ (p - 1) ^ 2 := by nlinarith

/-- As `m / φ(m)²` is multiplicative, `m ≤ 2 φ(m)²`. -/
theorem le_two_mul_totient_sq {m : ℕ} (hm : 1 ≤ m) : m ≤ 2 * φ m ^ 2 := by
  have multiplicative (a b : ℕ) (coprime : a.Coprime b) :
      ((a * b : ℕ) : ℝ) / φ (a * b) ^ 2 = a / φ a ^ 2 * (b / φ b ^ 2) := by
    rw [totient_mul coprime]
    push_cast
    ring
  have factor_le (p : ℕ) (hp : p ∈ m.factorization.support) :
      ((p ^ m.factorization p : ℕ) : ℝ) / φ (p ^ m.factorization p) ^ 2 ≤ if p = 2 then 2 else 1 := by
    have exp_pos : 1 ≤ m.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hp)
    refine (div_totient_sq_le (Nat.prime_of_mem_primeFactors hp) exp_pos).trans ?_
    split_ifs with pow_eq p_eq
    · rfl
    · exact absurd (Nat.prime_two.pow_eq_iff.1 pow_eq).1 p_eq
    all_goals norm_num
  have ratio_le : (m : ℝ) / φ m ^ 2 ≤ 2 :=
    calc (m : ℝ) / φ m ^ 2 = m.factorization.prod fun p j => ((p ^ j : ℕ) : ℝ) / φ (p ^ j) ^ 2 :=
          Nat.multiplicative_factorization (fun m => (m : ℝ) / φ m ^ 2) multiplicative (by simp) (by omega)
      _ ≤ ∏ p ∈ m.factorization.support, if p = 2 then 2 else 1 :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity) factor_le
      _ ≤ 2 := by rw [Finset.prod_ite_eq']; split_ifs <;> norm_num
  exact_mod_cast (div_le_iff₀ (by positivity)).1 ratio_le

theorem totient_two_pow (a : ℕ) : (2 ^ (a + 1)).totient = 2 ^ a := by simp [Nat.totient_prime_pow_succ Nat.prime_two]

end Nat
