/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import QL.Tactic.Small
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Field

/-! # The products `∏_(i < k) (q^n - q^i)` -/

public section

open Finset

variable {k n : ℕ}

theorem Nat.cast_prod_pow_sub {R : Type*} [CommRing R] {q : ℕ} (hq : 0 < q) (h : k ≤ n) :
    ((∏ i : Fin k, (q ^ n - q ^ i.1) : ℕ) : R) = ∏ i ∈ range k, ((q : R) ^ n - q ^ i) := by
  rw [Fin.prod_univ_eq_prod_range fun i => q ^ n - q ^ i, Nat.cast_prod]
  refine prod_congr rfl fun i hi => ?_
  rw [Nat.cast_sub (Nat.pow_le_pow_right hq ((mem_range.1 hi).le.trans h)), Nat.cast_pow, Nat.cast_pow]

theorem Finset.prod_pow_succ_sub {R : Type*} [CommRing R] (q : R) (n k : ℕ) :
    ∏ i ∈ range (k + 1), (q ^ (n + 1) - q ^ i) = q ^ k * (∏ i ∈ range k, (q ^ n - q ^ i)) * (q ^ (n + 1) - 1) := by
  rw [prod_range_succ', pow_zero, pow_eq_prod_const _ k, ← prod_mul_distrib]
  simp only [pow_succ', mul_sub]

theorem Finset.prod_pow_sub_pow {K : Type*} [Field K] {q : K} (hq : q ≠ 0) (h : k ≤ n) :
    ∏ i ∈ range k, (q ^ n - q ^ i) = q ^ (n * k) * ∏ i ∈ range k, (1 - (q ^ (n - k + i + 1))⁻¹) := by
  rw [← prod_range_reflect, pow_mul, pow_eq_prod_const _ k, ← prod_mul_distrib]
  refine prod_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 hi)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show i + j + 1 - 1 - i = j by omega, Nat.add_sub_cancel_left]
  field
