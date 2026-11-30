/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Field.Half
import QL.Comb.Sums
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! # Euler's function `∏ (1 - q ^ (-i))` -/

public section

namespace Real

open Finset

variable {q : ℝ}

theorem sum_inv_pow_succ_le (hq : 1 < q) (n : ℕ) : ∑ i ∈ range n, (q ^ (i + 1))⁻¹ ≤ (q - 1)⁻¹ := by
  have pos := one_pos.trans hq
  have geom := geom_sum_Ico_le_of_lt_one (m := 1) (n := n + 1) (inv_pos.2 pos).le (inv_lt_one_of_one_lt₀ hq)
  simp only [sum_Ico_eq_sum_range, Nat.add_sub_cancel, add_comm 1, inv_pow] at geom
  exact geom.trans_eq (by field_simp)

theorem one_sub_inv_pow_pos (hq : 2 ≤ q) (i : ℕ) : 0 < 1 - (q ^ (i + 1))⁻¹ := by
  linarith [inv_pow_succ_le_half hq i]

/-- The factors from the `m`-th on. -/
theorem one_sub_le_prod_one_sub_add (hq : 1 < q) (m k : ℕ) :
    1 - (q ^ m)⁻¹ * (q - 1)⁻¹ ≤ ∏ i ∈ range k, (1 - (q ^ (m + i + 1))⁻¹) := by
  refine le_trans ?_
    (one_sub_sum_le_prod_one_sub (fun _ _ => by positivity) fun _ _ => inv_le_one_of_one_le₀ (one_le_pow₀ hq.le))
  simp only [add_assoc, pow_add _ m, mul_inv, ← mul_sum]
  grw [sum_inv_pow_succ_le hq]

theorem one_sub_le_prod_one_sub (hq : 1 < q) (k : ℕ) : 1 - (q - 1)⁻¹ ≤ ∏ i ∈ range k, (1 - (q ^ (i + 1))⁻¹) := by
  simpa using one_sub_le_prod_one_sub_add hq 0 k

theorem lt_prod_one_sub_inv_pow (hq : 2 ≤ q) (n : ℕ) : 0.288 < ∏ i ∈ range n, (1 - (q ^ (i + 1))⁻¹) := by
  have nonneg (i : ℕ) : (0 : ℝ) ≤ 1 - (2 ^ (i + 1))⁻¹ := (one_sub_inv_pow_pos le_rfl i).le
  refine lt_of_lt_of_le ?_ (prod_le_prod₀ (fun i _ => nonneg i) fun i _ => by gcongr)
  rcases le_total n 10 with h | h
  · interval_cases n <;> norm_num [prod_range_succ]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [prod_range_add]
  refine lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left (one_sub_le_prod_one_sub_add one_lt_two 10 n) (prod_nonneg fun i _ => nonneg i))
  norm_num [prod_range_succ]

theorem one_le_inv_one_sub_inv_pow (hq : 2 ≤ q) (i : ℕ) : 1 ≤ (1 - (q ^ (i + 1))⁻¹)⁻¹ :=
  (one_le_inv₀ (one_sub_inv_pow_pos hq i)).2 (sub_le_self _ (by positivity))

theorem multipliable_inv_one_sub_inv_pow (hq : 2 ≤ q) : Multipliable fun i : ℕ => (1 - (q ^ (i + 1))⁻¹)⁻¹ := by
  have le (i : ℕ) : (1 - (q ^ (i + 1))⁻¹)⁻¹ - 1 ≤ 2⁻¹ ^ i := by
    have h₀ : 0 < (q ^ (i + 1))⁻¹ := by positivity
    have h₁ := inv_pow_succ_le_half hq i
    have h₂ : (q ^ (i + 1))⁻¹ ≤ 2⁻¹ ^ i * 2⁻¹ := by rw [← pow_succ, inv_pow]; gcongr
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have h : Summable fun i : ℕ => (1 - (q ^ (i + 1))⁻¹)⁻¹ - 1 :=
    .of_nonneg_of_le (fun i => sub_nonneg.2 (one_le_inv_one_sub_inv_pow hq i)) le
      (summable_geometric_of_lt_one (by norm_num) two_inv_lt_one)
  simpa using Real.multipliable_one_add_of_summable h

theorem prod_inv_one_sub_le_tprod (hq : 2 ≤ q) (s : Finset ℕ) :
    ∏ i ∈ s, (1 - (q ^ (i + 1))⁻¹)⁻¹ ≤ ∏' i : ℕ, (1 - (q ^ (i + 1))⁻¹)⁻¹ :=
  ge_of_tendsto (x := Filter.atTop) (multipliable_inv_one_sub_inv_pow hq).hasProd <|
    (Filter.eventually_ge_atTop s).mono fun _ ht => prod_le_prod_of_subset_of_one_le₀ ht
      (fun i _ => zero_le_one.trans (one_le_inv_one_sub_inv_pow hq i)) fun i _ _ =>
        one_le_inv_one_sub_inv_pow hq i

/-- `∏_{i ≥ 1} (1 - q^(-i))⁻¹ < 4` (P01, text after Theorem 24.5). -/
theorem tprod_inv_one_sub_lt (hq : 2 ≤ q) : ∏' i : ℕ, (1 - (q ^ (i + 1))⁻¹)⁻¹ < 4 := by
  have finite (n : ℕ) : ∏ i ∈ range n, (1 - (q ^ (i + 1))⁻¹)⁻¹ ≤ 0.288⁻¹ := by
    rw [prod_inv_distrib]
    exact inv_anti₀ (by norm_num) (lt_prod_one_sub_inv_pow hq n).le
  exact (le_of_tendsto' (multipliable_inv_one_sub_inv_pow hq).hasProd.tendsto_prod_nat finite).trans_lt (by norm_num)

end Real
