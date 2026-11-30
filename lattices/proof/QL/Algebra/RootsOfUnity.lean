/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import QL.Tactic.Small

/-! # Roots of unity: power sums, the roots of `X^n + 1`, the cyclotomic polynomials of the powers of two -/

public section

namespace IsPrimitiveRoot

open Finset

variable {F : Type*} [Field F] {ω : F} {n : ℕ}

/-- The `b`-th powers of the `n`-th roots of unity. -/
theorem sum_pow_zpow (h : IsPrimitiveRoot ω n) (b : ℤ) :
    ∑ u ∈ range n, (ω ^ u) ^ b = if (n : ℤ) ∣ b then (n : F) else 0 := by
  have swap (u : ℕ) : (ω ^ u) ^ b = (ω ^ b) ^ u := by rw [← zpow_natCast, ← zpow_natCast, zpow_comm]
  simp only [swap]
  split_ifs with dvd
  · simp [(h.zpow_eq_one_iff_dvd b).2 dvd]
  · rw [geom_sum_eq ((h.zpow_eq_one_iff_dvd b).not.2 dvd), ← swap, h.pow_eq_one, one_zpow, sub_self, zero_div]

/-! ## The roots `ω^(2j+1)` of `X^n + 1` -/

variable (hω : IsPrimitiveRoot ω (2 * n))
include hω

theorem odd_pow_pow (hn : 0 < n) (j : ℕ) : (ω ^ (2 * j + 1)) ^ n = -1 := by
  rw [pow_right_comm, (hω.pow (by omega) (mul_comm ..)).eq_neg_one_of_two_right, Odd.neg_one_pow ⟨j, rfl⟩]

theorem odd_pow_injective : Function.Injective fun j : Fin n => ω ^ (2 * j.1 + 1) := fun j l e =>
  Fin.ext (by have := hω.pow_inj (by omega) (by omega) e; omega)

/-- The orthogonality relations for the roots of `X^n + 1`. -/
theorem sum_odd_pow {i l : ℕ} (hi : i < n) (hl : l < n) :
    ∑ j ∈ range n, (ω ^ (2 * j + 1)) ^ i * (ω ^ (2 * j + 1))⁻¹ ^ l = if i = l then (n : F) else 0 := by
  have ne := hω.ne_zero (by omega)
  have term (j : ℕ) : (ω ^ (2 * j + 1)) ^ i * (ω ^ (2 * j + 1))⁻¹ ^ l =
      ((ω ^ 2) ^ j) ^ (i - l : ℤ) * ω ^ (i - l : ℤ) := by
    rw [← mul_zpow, ← pow_mul ω 2, ← pow_succ, zpow_sub₀ (pow_ne_zero _ ne), zpow_natCast, zpow_natCast, inv_pow,
      div_eq_mul_inv]
  have dvd_iff : (n : ℤ) ∣ i - l ↔ i = l :=
    ⟨fun h => by have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by omega); omega, fun h => by simp [h]⟩
  simp only [term, ← sum_mul, (hω.pow (by omega) rfl).sum_pow_zpow, dvd_iff]
  split_ifs with h <;> simp [h]

end IsPrimitiveRoot

namespace QL

open Polynomial

theorem cyclotomic_two_pow (R : Type) [CommRing R] (a : ℕ) : cyclotomic (2 ^ (a + 1)) R = X ^ 2 ^ a + 1 := by
  rw [cyclotomic_prime_pow_eq_geom_sum Nat.prime_two]
  simp [Finset.sum_range_succ, add_comm]

theorem isPrimitiveRoot_two_pow {M : Type} [CommMonoid M] {x : M} (k : ℕ) (ne : x ^ 2 ^ k ≠ 1)
    (eq : x ^ 2 ^ (k + 1) = 1) : IsPrimitiveRoot x (2 ^ (k + 1)) :=
  orderOf_eq_prime_pow ne eq ▸ .orderOf x

/-- A root of `X^(2^a) + 1` has the order `2^(a+1)`, unless the characteristic is two. -/
theorem isPrimitiveRoot_of_pow {K : Type} [Field K] [NeZero (2 : K)] {ζ : K} {a : ℕ} (hζ : ζ ^ 2 ^ a = -1) :
    IsPrimitiveRoot ζ (2 ^ (a + 1)) :=
  isPrimitiveRoot_two_pow a (hζ ▸ fun e => two_ne_zero (by linear_combination -e : (2 : K) = 0))
    (by rw [pow_succ, pow_mul, hζ, neg_one_sq])

end QL
