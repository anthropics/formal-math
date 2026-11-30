/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import QL.Tactic.Num.Sign
import Mathlib.NumberTheory.ZetaValues
import QL.Num.Special.Exp
import QL.Num.Series.Harmonic

/-! # Values of the zeta function -/

public section

namespace Real

open Finset

theorem hasSum_re_zeta {k : ℕ} (hk : 2 ≤ k) : HasSum (fun d : ℕ => 1 / (d + 1 : ℝ) ^ k) (riemannZeta k).re := by
  have all : HasSum (fun d : ℕ => 1 / (d : ℝ) ^ k) (riemannZeta k).re := by
    convert (summable_one_div_nat_pow.2 hk).hasSum
    rw [zeta_nat_eq_tsum_of_gt_one hk, ← Complex.ofReal_re (∑' _, _), Complex.ofReal_tsum]
    simp
  simpa [show k ≠ 0 by omega] using (hasSum_nat_add_iff' 1).2 all

theorem ofReal_zeta {n : ℕ} (hn : 2 ≤ n) :
    ENNReal.ofReal (riemannZeta n).re = ∑' j : ℕ, .ofReal (1 / (j + 1 : ℝ) ^ n) := by
  have series := hasSum_re_zeta hn
  rw [← series.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) series.summable]

@[sign] theorem one_le_re_zeta {k : ℕ} (hk : 2 ≤ k) : 1 ≤ (riemannZeta k).re := by
  simpa using le_hasSum (hasSum_re_zeta hk) 0 fun _ _ => by positivity

/-- The first `K` terms, and an integral for the others. -/
theorem re_zeta_le (s : ℕ) {K : ℕ} (hK : 0 < K) : (riemannZeta (s + 2 : ℕ)).re ≤
    ∑ d ∈ range K, 1 / (d + 1 : ℝ) ^ (s + 2) + 1 / ((s + 1) * (K : ℝ) ^ (s + 1)) := by
  have series := hasSum_re_zeta (Nat.le_add_left 2 s)
  rw [← series.tsum_eq, ← series.summable.sum_add_tsum_nat_add K]
  gcongr
  simpa [add_comm (K : ℝ), add_assoc] using tsum_one_div_pow_le (c := K) (k := s + 1) (mod_cast hK) (by omega)

private theorem re_zeta_le_exp (s : ℕ) : (riemannZeta (7 + s + 2 : ℕ)).re ≤ exp (5 / 2048 * 2⁻¹ ^ s) := by
  have tail : 1 / ((((7 + s : ℕ) : ℝ) + 1) * 2 ^ (7 + s + 1)) ≤ 1 / (8 * 2 ^ (7 + s + 1)) := by
    gcongr
    num
  calc _ ≤ 1 + (2 ^ (7 + s + 2))⁻¹ + 1 / (8 * 2 ^ (7 + s + 1) : ℝ) := by
        refine (re_zeta_le _ (K := 2) zero_lt_two).trans (add_le_add ?_ (mod_cast tail))
        norm_num [sum_range_succ]
    _ = 5 / 2048 * 2⁻¹ ^ s + 1 := by
        rw [inv_pow]
        field
    _ ≤ exp (5 / 2048 * 2⁻¹ ^ s) := add_one_le_exp _

/-- The product `ζ(2) ζ(3) ⋯` is less than `2.3`. -/
theorem prod_re_zeta_lt (N : ℕ) : ∏ s ∈ range N, (riemannZeta (s + 2 : ℕ)).re < 2.3 := by
  have one_le (s : ℕ) : 1 ≤ (riemannZeta (s + 2 : ℕ)).re := one_le_re_zeta (by omega)
  have nonneg (s : ℕ) := zero_le_one.trans (one_le s)
  have head : ∏ s ∈ range 7, (riemannZeta (s + 2 : ℕ)).re ≤ 2.288 := by
    refine (prod_le_prod₀ (fun s _ => nonneg s) fun s _ => re_zeta_le s (K := 20) (by norm_num)).trans ?_
    norm_num [prod_range_succ, sum_range_succ]
  have geometric : ∑ s ∈ range N, (2⁻¹ : ℝ) ^ s ≤ 2 := by simpa using sum_geometric_two_le N
  have tail : ∏ s ∈ range N, (riemannZeta (7 + s + 2 : ℕ)).re ≤ 1.005 :=
    calc _ ≤ ∏ s ∈ range N, exp (5 / 2048 * 2⁻¹ ^ s) := prod_le_prod₀ (fun s _ => nonneg _) fun s _ => re_zeta_le_exp s
      _ ≤ exp (5 / 2048 * 2) := by
          rw [← exp_sum, ← mul_sum]
          gcongr
      _ ≤ 1.005 := (exp_le_quadratic (by norm_num) (by norm_num)).trans (by norm_num)
  calc _ ≤ ∏ s ∈ range (7 + N), (riemannZeta (s + 2 : ℕ)).re :=
        prod_le_prod_of_subset_of_one_le₀ (range_mono (by omega)) (fun s _ => nonneg s) fun s _ _ => one_le s
    _ ≤ 2.288 * 1.005 := by
        rw [prod_range_add]
        exact mul_le_mul head tail (prod_nonneg fun s _ => nonneg _) (by norm_num)
    _ < 2.3 := by norm_num

end Real
