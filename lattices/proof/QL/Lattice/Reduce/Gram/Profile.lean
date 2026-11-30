/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Cast

/-! # The arithmetic of reduced bases [LLL82, (1.7), (1.8)]

The numbers `g i` are the squared Gram-Schmidt norms, of vectors or of a Gram matrix. Size reduction bounds `‖b_k‖²` by
`g k + 1 / 4 * ∑ i ∈ Iio k, g i`; in a reduced basis the `g i` drop by at most the factor two from place to place. -/

public section

namespace QL

open Finset

variable {n : ℕ} {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {a g : Fin n → K} {k : Fin n} {r : K}

/-- Siegel's condition along a chain of indices. -/
theorem le_two_pow_mul_of_succ (h : ∀ i j : Fin n, j.1 = i.1 + 1 → g i ≤ 2 * g j) {j i : Fin n} (hji : j ≤ i) :
    g j ≤ 2 ^ ((i : ℕ) - j) * g i := by
  obtain ⟨i, hi⟩ := i
  induction i, (show (j : ℕ) ≤ i from hji) using Nat.le_induction with
  | base => simp
  | succ i hle ih =>
    refine (ih (by omega) hle).trans ?_
    rw [Nat.sub_add_comm hle, pow_succ, mul_assoc]
    gcongr
    exact h _ _ rfl

theorem add_quarter_sum_le_sum (h0 : ∀ i, 0 ≤ g i) (k) : g k + 1 / 4 * ∑ i ∈ Iio k, g i ≤ ∑ i ∈ Iic k, g i := by
  rw [← Iio_insert, sum_insert notMem_Iio_self]
  linarith [sum_nonneg (s := Iio k) fun i _ => h0 i]

theorem add_quarter_sum_le (le : ∀ i ≤ k, g i ≤ r) : g k + 1 / 4 * ∑ i ∈ Iio k, g i ≤ (k + 1 + 3) / 4 * r := by
  have earlier := sum_le_card_nsmul (Iio k) g r fun i hi => le i (mem_Iio.1 hi).le
  rw [Fin.card_Iio, nsmul_eq_mul] at earlier
  linarith [le k le_rfl]

section
variable (drop : ∀ i ≤ k, g i ≤ 2 ^ ((k : ℕ) - i) * g k)
include drop

theorem sum_Iic_le_two_pow : ∑ i ∈ Iic k, g i ≤ (2 ^ (k + 1 : ℕ) - 1) * g k := by
  have geometric : ∑ i ∈ Iic k, (2 : K) ^ ((k : ℕ) - i) = 2 ^ (k + 1 : ℕ) - 1 := by
    refine (sum_map _ Fin.valEmbedding fun i => (2 : K) ^ (k + 1 - 1 - i)).symm.trans ?_
    rw [Fin.map_valEmbedding_Iic, ← Nat.range_succ_eq_Iic, sum_range_reflect (fun i => (2 : K) ^ i),
      geom_sum_eq (by norm_num)]
    norm_num
  rw [← geometric, sum_mul]
  exact sum_le_sum fun i hi => drop i (mem_Iic.1 hi)

theorem sum_Iic_le_two_pow_card (h0 : 0 ≤ g k) : ∑ i ∈ Iic k, g i ≤ 2 ^ n * g k :=
  (sum_Iic_le_two_pow drop).trans
    (mul_le_mul_of_nonneg_right ((sub_le_self _ zero_le_one).trans (pow_le_pow_right₀ one_le_two k.2)) h0)

theorem add_quarter_sum_le_two_pow (h0 : 0 ≤ g k) :
    g k + 1 / 4 * ∑ i ∈ Iio k, g i ≤ 2 ^ (k : ℕ) * g k := by
  have sum := sum_Iic_le_two_pow drop
  rw [← Iio_insert, sum_insert notMem_Iio_self, pow_succ] at sum
  linarith [le_mul_of_one_le_left h0 (one_le_pow₀ (n := k) one_le_two)]

end

theorem prod_le_two_pow_mul (h0 : ∀ i, 0 ≤ a i) (le : ∀ i, a i ≤ 2 ^ (i : ℕ) * g i) :
    ∏ i, a i ≤ 2 ^ (n * (n - 1) / 2) * ∏ i, g i := by
  rw [← sum_range_id, ← Fin.sum_univ_eq_sum_range (fun i => i), ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  exact prod_le_prod₀ (fun i _ => h0 i) fun i _ => le i

/-- The product of numbers `g_i ≤ 2^(j - i) t`, `1 ≤ i ≤ j`. -/
theorem prod_le_of_le_two_pow {j : ℕ} {g : Fin j → ℝ} {t : ℝ} (h0 : ∀ i, 0 ≤ g i)
    (h : ∀ i, g i ≤ 2 ^ (j - 1 - i) * t) : ∏ i, g i ≤ (2 ^ ((j - 1 : ℝ) / 2) * t) ^ j := by
  have exponent : (∑ i : Fin j, (j - 1 - i) : ℕ) = (j - 1 : ℝ) / 2 * j := by
    rw [Fin.sum_univ_eq_sum_range (j - 1 - ·), sum_range_reflect fun i => i, sum_range_id, ← Nat.choose_two_right,
      Nat.cast_choose_two]
    ring
  refine (prod_le_prod₀ (fun i _ => h0 i) fun i _ => h i).trans_eq ?_
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, Fin.prod_const, mul_pow, ← Real.rpow_natCast, exponent,
    Real.rpow_mul_natCast zero_le_two]

theorem le_sqrt_two_pow_mul {x y : ℝ} {m : ℕ} (hy : 0 ≤ y) (h : x ^ 2 ≤ 2 ^ m * y ^ 2) : x ≤ √2 ^ m * y :=
  le_of_sq_le_sq (by rwa [mul_pow, pow_right_comm, Real.sq_sqrt zero_le_two]) (by positivity)

end QL
