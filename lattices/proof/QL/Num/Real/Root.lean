/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Field.Half
import Mathlib.Analysis.MeanInequalities
import Mathlib.Order.Monotone.Odd

/-! # Roots and real powers -/

public section

namespace Real

variable {x y : ℝ} {a c n : ℕ}

/-! ## Square roots -/

theorem abs_sqrt_sub_mul_le (x y : ℝ) : |√x - √y| * (√x + √y) ≤ |x - y| := by
  rw [← abs_of_nonneg (by positivity : 0 ≤ √x + √y), ← abs_mul, mul_comm, ← sq_sub_sq, sq_sqrt', sq_sqrt']
  exact abs_max_sub_max_le_abs ..

theorem sq_sqrt_sub_sqrt_le (x y : ℝ) : (√x - √y) ^ 2 ≤ |x - y| := by
  rw [← sq_abs, sq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (abs_sqrt_sub_mul_le x y)
  exact (abs_sub ..).trans_eq (by simp [abs_of_nonneg])

theorem abs_sqrt_sub_le {ε : ℝ} (h : |x - y| ≤ ε ^ 2) (h0 : 0 ≤ ε) : |√x - √y| ≤ ε :=
  abs_le_of_sq_le_sq ((sq_sqrt_sub_sqrt_le x y).trans h) h0

theorem sq_sqrt_add_sqrt_le (hx : 0 ≤ x) (hy : 0 ≤ y) : (√x + √y) ^ 2 ≤ 2 * (x + y) := by
  simpa only [sq_sqrt hx, sq_sqrt hy] using add_sq_le (a := √x) (b := √y)

theorem sqrt_le_abs_add_one (x : ℝ) : √x ≤ |x| + 1 :=
  sqrt_le_iff.2 ⟨by positivity, by nlinarith [le_abs_self x, abs_nonneg x]⟩

theorem le_iSup_sqrt_sq {ι : Type*} [Finite ι] (f : ι → ℝ) (i : ι) : f i ≤ (⨆ i, √(f i)) ^ 2 :=
  (sqrt_le_iff.1 (le_ciSup (Set.finite_range fun i => √(f i)).bddAbove i)).2

@[bound] theorem sqrt_natCast_le (n : ℕ) : √n ≤ n :=
  sqrt_le_iff.2 ⟨n.cast_nonneg, mod_cast Nat.le_self_pow two_ne_zero n⟩

theorem sqrt_pow_eq (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = √x ^ n := by
  rw [sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, mul_self_sqrt hx]

theorem sqrt_two_pow_le (h : a ≤ c) : √2 ^ a ≤ 2 ^ c :=
  (pow_le_pow_left₀ (by positivity) (sqrt_le_iff.2 (by norm_num)) a).trans (pow_le_pow_right₀ one_le_two h)

theorem four_pow_eq (n : ℕ) : (4 : ℝ) ^ n = (2 ^ n) ^ 2 := by rw [← pow_mul, pow_mul']; norm_num

theorem sqrt_four_pow (i : ℕ) : √(4 ^ i) = 2 ^ i := by rw [four_pow_eq, sqrt_sq (by positivity)]

theorem sqrt_four_pow_mul (i : ℕ) (x : ℝ) : √(4 ^ i * x) = 2 ^ i * √x := by
  rw [sqrt_mul (by positivity), sqrt_four_pow]

theorem sqrt_div_four_pow (x : ℝ) (i : ℕ) : √(x / 4 ^ i) = √x / 2 ^ i := by
  rw [sqrt_div' _ (by positivity), sqrt_four_pow]

@[bound] theorem sqrt_le_of_le_sq (hy : 0 ≤ y) (h : x ≤ y ^ 2) : √x ≤ y := sqrt_le_iff.2 ⟨hy, h⟩

attribute [bound] le_sqrt_of_sq_le lt_sqrt_of_sq_lt
attribute [num sqrt] mul_self_sqrt

/-! ## Real powers -/

theorem rpow_half (hx : 0 ≤ x) (n : ℕ) : x ^ ((n : ℝ) / 2) = √x ^ n := by
  rw [rpow_div_two_eq_sqrt _ hx, rpow_natCast]

theorem rpow_half_sq (hx : 0 ≤ x) (y : ℝ) : (x ^ (y / 2)) ^ 2 = x ^ y := by
  rw [← rpow_mul_natCast hx]; norm_num

theorem rpow_div_pow (hn : n ≠ 0) (hx : 0 ≤ x) (p : ℕ) : (x ^ (p / n : ℝ)) ^ n = x ^ p := by
  rw [← rpow_mul_natCast hx, div_mul_cancel₀ _ (mod_cast hn), rpow_natCast]

theorem rpow_div_le_iff (hn : n ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) : x ^ (p / n : ℝ) ≤ y ↔ x ^ p ≤ y ^ n := by
  rw [← pow_le_pow_iff_left₀ (by positivity) hy hn, rpow_div_pow hn hx]

theorem le_rpow_div_iff (hn : n ≠ 0) (hx : 0 ≤ x) (hy : 0 ≤ y) (p : ℕ) : y ≤ x ^ (p / n : ℝ) ↔ y ^ n ≤ x ^ p := by
  rw [← pow_le_pow_iff_left₀ hy (by positivity) hn, rpow_div_pow hn hx]

@[bound]
theorem rpow_le_pow (hx : 1 ≤ x) (h : y ≤ n) : x ^ y ≤ x ^ n := rpow_natCast x n ▸ rpow_le_rpow_of_exponent_le hx h

/-- The inequality of the arithmetic and the geometric mean. -/
theorem prod_le_mean_pow {ι : Type*} {s : Finset ι} (ne : s.card ≠ 0) {t : ι → ℝ} (h : ∀ i, 0 ≤ t i) :
    ∏ i ∈ s, t i ≤ ((∑ i ∈ s, t i) / s.card) ^ s.card := by
  have prod_nonneg : 0 ≤ ∏ i ∈ s, t i := Finset.prod_nonneg fun i _ => h i
  have := geom_mean_le_arith_mean_weighted s (fun _ => (s.card : ℝ)⁻¹) t (fun _ _ => by positivity)
    (by simp [ne]) fun i _ => h i
  rw [finsetProd_rpow _ _ fun i _ => h i, ← Finset.mul_sum, inv_mul_eq_div] at this
  exact (rpow_inv_natCast_pow prod_nonneg ne).ge.trans (pow_le_pow_left₀ (rpow_nonneg prod_nonneg _) this _)

/-! ## Powers that keep the sign -/

theorem strictMono_mul_abs (k : ℕ) : StrictMono fun x : ℝ => x * |x| ^ k := by
  refine strictMono_of_odd_strictMonoOn_nonneg (by simp) fun x hx y hy lt => ?_
  simpa only [abs_of_nonneg hx.out, abs_of_nonneg hy.out, ← pow_succ'] using pow_lt_pow_left₀ lt hx k.succ_ne_zero

/-- From the exponent `k + 1` to its multiple `(k + 1) (l + 1)`. -/
theorem mul_abs_pow_raise {r : ℝ} {k : ℕ} (h : x * |x| ^ k = r) (l : ℕ) :
    x * |x| ^ (k + (k + 1) * l) = r * |r| ^ l := by
  rw [← h, abs_mul, abs_pow, abs_abs, ← pow_succ', pow_add, pow_mul, mul_assoc]

end Real
