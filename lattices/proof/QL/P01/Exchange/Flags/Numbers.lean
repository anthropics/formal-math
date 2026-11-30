/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Eight.Isometry.Any
import QL.Num.Logs.Basic

/-! # Step 3 of the proof of Theorem 40.3

A constant that bounds an exponential is written `2^C`, so that `C` is a numeral that can be evaluated. -/

public section

namespace QL.Exchange

open QL.Eight Real Finset

private theorem logb_four_mul {x : ℝ} (hx : 0 < x) : logb 2 (4 * x) = logb 2 x + 2 := by
  rw [show 4 * x = 2 * (2 * x) by ring, Real.logb_two_mul (by positivity), Real.logb_two_mul hx]; ring

/-- Proof of Theorem 40.3, before Step 1: `2^j₀ < 4se`, … -/
theorem two_pow_clog_lt {s e : ℕ} (hs : 1 ≤ s) (he : 1 ≤ e) : 2 ^ Nat.clog 2 (2 * s * e) < 4 * s * e :=
  (Nat.pow_clog_lt_mul one_lt_two (by positivity)).trans_eq (by ring)

/-- … and `4se ≤ 4m²`. -/
theorem two_pow_clog_lt_sq {m s e : ℕ} (hs : 1 ≤ s) (sm : s ≤ m) (he : 1 ≤ e) (em : e ≤ m) :
    2 ^ Nat.clog 2 (2 * s * e) < 4 * m ^ 2 :=
  (two_pow_clog_lt hs he).trans_le (by rw [sq, mul_assoc]; gcongr)

private theorem prod_map_eq (f : ℕ → ℕ) (l : List ℕ) : (l.map f).prod = ∏ j ∈ range l.length, f (l.getD j 0) := by
  induction l with
  | nil => simp
  | cons x l ih => simp [prod_range_succ', ih, mul_comm]

/-- Proof of Theorem 40.3, Step 3: the bound of Theorem 39.6 for rank `2m` is at most
`(D + d)^(2 lg 2m) ∏_(j < j₀) (W_j + d) β^C` with `d ≤ C lg²(4m)`, if `min(D, 2 μ_j) ≤ W_j`. -/
private theorem exists_anySteps_le (C : ℕ) : ∃ᵈ C' : ℕ, ∀ {m D β : ℕ} {μ : List ℕ} {W : ℕ → ℕ}, 1 ≤ m →
    (∀ j < μ.length, min D (2 * μ.getD j 0) ≤ W j) → ∃ d : ℕ, 1 < d ∧ d ≤ C' * logb 2 (4 * m) ^ 2 ∧
      anySteps C (2 * m) D μ β ≤
        (D + d : ℝ) ^ (2 * logb 2 (2 * m)) * (∏ j ∈ range μ.length, (W j + d : ℝ)) * β ^ C := by
  refine ⟨3 * C + 1, fun {m D β μ W} hm hW => ⟨⌈C * logb 2 (4 * (2 * m : ℕ)) ^ 2⌉₊ + 2, by omega, ?_, ?_⟩⟩
  · logs
  · have rank : (1 : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    have lg := logb_nonneg one_lt_two rank
    simp only [anySteps]
    generalize ⌈C * logb 2 (4 * (2 * m : ℕ)) ^ 2⌉₊ = d
    have hd : (if μ = [] then 0 else d) ≤ d + 2 := by split <;> omega
    generalize (if μ = [] then 0 else d) = d' at hd
    rw [prod_map_eq]
    push_cast
    gcongr with j hj
    · exact_mod_cast hd
    · exact_mod_cast hW j (mem_range.1 hj)
    · exact_mod_cast hd

/-- Proof of Theorem 40.3, Step 3: `(1 + d/D)^(2 lg 2m + j₀) ≤ C`. For small `m` base and exponent are bounded; for
large `m` the power is at most `exp (4 C lg³(4m) / 2m)`. -/
private theorem exists_one_add_le (C : ℕ) :
    ∃ᵈ C' : ℕ, ∀ {m D d j₀ : ℕ}, 1 ≤ m → 2 * m ≤ D → d ≤ C * logb 2 (4 * m) ^ 2 →
    2 ^ j₀ < 4 * m ^ 2 → (1 + d / D : ℝ) ^ (2 * logb 2 (2 * m) + j₀) ≤ 2 ^ C' := by
  refine ⟨8 * (32 * C + 1).size ^ 2 + 2 * 306, fun {m D d j₀} hm hD hd hj => ?_⟩
  have rank : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have lg_two := logb_nonneg one_lt_two (by linarith : (1 : ℝ) ≤ 2 * m)
  have rank_le : (2 * m : ℝ) ≤ D := by exact_mod_cast hD
  have exponent : 2 * logb 2 (2 * m) + j₀ ≤ 4 * logb 2 (2 * m) := by logs
  have size : (32 * C + 1 : ℝ) ≤ 2 ^ (32 * C + 1).size := by exact_mod_cast (32 * C + 1).lt_size_self.le
  generalize (32 * C + 1).size = n at *
  have lg_four := logb_nonneg one_lt_two (by linarith : (1 : ℝ) ≤ 4 * m)
  have root (k : ℕ) (hk : k ≠ 0) : logb 2 (4 * m) ^ k ≤ (2 * k) ^ k * (4 * m) := by
    calc _ ≤ (2 / (k : ℝ)⁻¹ * (4 * m : ℝ) ^ (k : ℝ)⁻¹) ^ k := by
          gcongr
          exact logb_le_rpow (by linarith) (by positivity)
      _ = _ := by rw [mul_pow, rpow_inv_natCast_pow (by positivity) hk, div_inv_eq_mul]
  refine (rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (by positivity)) exponent).trans ?_
  rw [pow_add]
  rcases le_total (2 * m : ℝ) ((2 ^ n) ^ 2) with small | large
  · have ratio : (d / D : ℝ) ≤ 32 * C := by logs [root 2 two_ne_zero]
    have short : logb 2 (2 * m) ≤ 2 * n := by logs
    have base : (1 + d / D : ℝ) ≤ 2 ^ n := by linarith
    logs
  · have cube : C * logb 2 (4 * m) ^ 3 * 4 ≤ 306 * (2 * m) := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have constant : (32 * C : ℝ) ^ 2 ≤ 2 * m := (pow_le_pow_left₀ (by positivity) (by linarith) 2).trans large
      have product := mul_le_mul constant (root 6 (by norm_num)) (by positivity) (by positivity)
      push_cast at product
      nlinarith [sq_nonneg (m : ℝ)]
    have two : logb 2 (2 * m) ≤ logb 2 (4 * m) := logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
    calc _ ≤ exp (d / D) ^ (4 * logb 2 (2 * m)) := by gcongr; linarith [add_one_le_exp (d / D : ℝ)]
      _ = exp (d / D * (4 * logb 2 (2 * m))) := (exp_mul ..).symm
      _ ≤ exp (C * logb 2 (4 * m) ^ 2 / (2 * m) * (4 * logb 2 (4 * m))) := by gcongr
      _ ≤ exp 306 := by logs
      _ ≤ _ := by logs

/-- Proof of Theorem 40.3, Step 3, in (c), where `j₀ < lg 4e`: the bound is at most
`D^(2 lg 2m + lg 4e) β^C = D^(lg(m² e)) D⁴ β^C`. -/
private theorem exists_residue (C c : ℕ) : ∃ᵈ c' : ℕ, ∀ {m D d e j₀ : ℕ} {β : ℝ}, 1 ≤ e → e ≤ m → 2 * m ≤ D →
    d ≤ C * logb 2 (4 * m) ^ 2 → 2 ^ j₀ < 4 * e → 2 ≤ β → j₀ < logb 2 (4 * e) ∧
    (D + d : ℝ) ^ (2 * logb 2 (2 * m)) * (∏ _j ∈ range j₀, (D + d : ℝ)) * β ^ c ≤
      (D : ℝ) ^ (2 * logb 2 (2 * m) + logb 2 (4 * e)) * β ^ c' ∧
    (D : ℝ) ^ (2 * logb 2 (2 * m) + logb 2 (4 * e)) * β ^ c' = D ^ logb 2 (m ^ 2 * e) * D ^ 4 * β ^ c' := by
  obtain ⟨k, hC'⟩ := exists_one_add_le C
  refine ⟨k + c, fun {m D d e j₀ β} he em hD hd hj hβ => ?_⟩
  have rank : (1 : ℝ) ≤ m := by exact_mod_cast he.trans em
  have one_le : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have depth : j₀ < logb 2 (4 * e) := lt_logb_of_two_pow_lt (by exact_mod_cast hj)
  refine ⟨depth, ?_, ?_⟩
  · have ratio := (hC' (he.trans em) hD hd (hj.trans_le (by nlinarith))).trans (pow_le_pow_left₀ two_pos.le hβ k)
    rw [prod_const, card_range, ← rpow_natCast _ j₀, ← rpow_add (by positivity),
      show (D + d : ℝ) = D * (1 + d / D) by field_simp, mul_rpow (by positivity) (by positivity), pow_add, mul_assoc]
    gcongr
  · logs

/-- Proof of Theorem 40.3, Step 3, in (a): fewer than `lg d` of the numbers `2^(j+2) u` are less than `d`. -/
private theorem card_lt {d u : ℕ} (j₀ : ℕ) (hd : 1 < d) (hu : 1 ≤ u) :
    #{j ∈ range j₀ | 2 ^ (j + 2) * u < d} < logb 2 d := by
  refine lt_logb_of_two_pow_lt ?_
  rcases e : #{j ∈ range j₀ | 2 ^ (j + 2) * u < d} with _ | k
  · exact_mod_cast hd
  obtain ⟨j, hj, hk⟩ : ∃ j ∈ {j ∈ range j₀ | 2 ^ (j + 2) * u < d}, k ≤ j := by
    by_contra! h
    have := card_le_card fun j hj => mem_range.2 (h j hj)
    rw [card_range] at this
    omega
  have pow_le : 2 ^ (k + 1) ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right two_pos (by omega)
  exact_mod_cast (pow_le.trans (Nat.le_mul_of_pos_right _ hu)).trans_lt (mem_filter.1 hj).2

/-- Proof of Theorem 40.3, Step 3, in (a): the sum of the `d/(2^(j+2) u)` over the others is at most `2`. -/
private theorem sum_le {d u : ℕ} (j₀ : ℕ) (hu : 1 ≤ u) :
    ∑ j ∈ range j₀ with ¬ 2 ^ (j + 2) * u < d, (d / (2 ^ (j + 2) * u) : ℝ) ≤ 2 := by
  suffices ∑ j ∈ range j₀ with ¬ 2 ^ (j + 2) * u < d, (d / (2 ^ (j + 2) * u) : ℝ) +
      2 * min 1 (d / (2 ^ (j₀ + 2) * u) : ℝ) ≤ 2 by
    have : (0 : ℝ) ≤ min 1 (d / (2 ^ (j₀ + 2) * u) : ℝ) := by positivity
    linarith
  induction j₀ with
  | zero => simp
  | succ n ih =>
    rw [sum_filter, sum_range_succ, ← sum_filter]
    split_ifs with h
    · rw [min_eq_left ((one_le_div (by positivity)).2 (by exact_mod_cast h.le))] at ih
      linarith [min_le_left 1 (d / (2 ^ (n + 1 + 2) * u) : ℝ)]
    · rw [min_eq_right ((div_le_one (by positivity)).2 (by exact_mod_cast not_lt.1 h))] at ih
      have : (d / (2 ^ (n + 2) * u) : ℝ) = 2 * (d / (2 ^ (n + 1 + 2) * u)) := by field_simp; ring
      linarith [min_le_right 1 (d / (2 ^ (n + 1 + 2) * u) : ℝ)]

/-- Proof of Theorem 40.3, Step 3, in (a): `∏_j (1 + d/W_j) ≤ C (2d)^(lg d)`. -/
private theorem exists_prod_le (C : ℕ) :
    ∃ᵈ C' : ℕ, ∀ {m D d u j₀ : ℕ}, 1 ≤ m → 2 * m ≤ D → 1 < d → d ≤ C * logb 2 (4 * m) ^ 2 →
    1 ≤ u → 2 ^ j₀ < 4 * m ^ 2 →
    ∏ j ∈ range j₀, (1 + d / (min D (2 ^ (j + 2) * u) : ℕ) : ℝ) ≤ 2 ^ C' * (2 * d) ^ logb 2 d := by
  obtain ⟨C', hC'⟩ := exists_one_add_le C
  refine ⟨C' + 2 * 2, fun {m D d u j₀} hm hD hd hd' hu hj => ?_⟩
  have one_le_m : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have one_le_u : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have one_le_d : (1 : ℝ) ≤ d := by exact_mod_cast hd.le
  have ratio : (1 + d / D : ℝ) ^ j₀ ≤ 2 ^ C' := by
    refine le_trans ?_ (hC' hm hD hd' hj)
    logs
  have few : ∏ j ∈ range j₀ with 2 ^ (j + 2) * u < d, (1 + d / (2 ^ (j + 2) * u) : ℝ) ≤ (2 * d) ^ logb 2 d := by
    calc _ ≤ ∏ j ∈ range j₀ with 2 ^ (j + 2) * u < d, (2 * d : ℝ) := by
          gcongr with j
          have : (1 : ℝ) ≤ 2 ^ (j + 2) * u := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) one_le_u
          linarith [div_le_self (by positivity : (0 : ℝ) ≤ d) this]
      _ ≤ _ := by
        rw [prod_const, ← rpow_natCast]
        gcongr
        · linarith
        · exact (card_lt j₀ hd hu).le
  have others : ∏ j ∈ range j₀ with ¬ 2 ^ (j + 2) * u < d, (1 + d / (2 ^ (j + 2) * u) : ℝ) ≤ exp 2 := by
    refine le_trans ?_ (exp_le_exp.2 (sum_le (d := d) j₀ hu))
    rw [exp_sum]
    gcongr with j
    linarith [add_one_le_exp (d / (2 ^ (j + 2) * u) : ℝ)]
  calc _ ≤ ∏ j ∈ range j₀, (1 + d / D : ℝ) * (1 + d / (2 ^ (j + 2) * u)) := by
        gcongr with j
        have left : (0 : ℝ) ≤ d / D := by positivity
        have right : (0 : ℝ) ≤ d / (2 ^ (j + 2) * u) := by positivity
        rcases min_choice D (2 ^ (j + 2) * u) with e | e <;> rw [e] <;> push_cast <;> nlinarith [mul_nonneg left right]
    _ ≤ 2 ^ C' * ((2 * d) ^ logb 2 d * exp 2) := by
      rw [prod_mul_distrib, prod_const, card_range, ← prod_filter_mul_prod_filter_not _ fun j => 2 ^ (j + 2) * u < d]
      gcongr
    _ ≤ _ := by logs

/-- Proof of Theorem 40.3, Step 3, in (a): `C (2d)^(lg d) ≤ (2m)^C`. -/
private theorem exists_le_pow (C k : ℕ) : ∃ᵈ c : ℕ, ∀ {m d : ℕ}, 1 ≤ m → 1 < d → d ≤ C * logb 2 (4 * m) ^ 2 →
    2 ^ k * (2 * d) ^ logb 2 d ≤ (2 * m : ℝ) ^ c := by
  refine ⟨k + (2 * (2 * C).size ^ 2 + 256), fun {m d} hm hd hd' => ?_⟩
  have one_le_m : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have one_le_d : (1 : ℝ) ≤ d := by exact_mod_cast hd.le
  have lg_m := logb_nonneg one_lt_two one_le_m
  have size : (2 * C : ℝ) ≤ 2 ^ (2 * C).size := by exact_mod_cast (2 * C).lt_size_self.le
  generalize (2 * C).size = n at *
  have lg_d := logb_nonneg one_lt_two (by linarith : (1 : ℝ) ≤ 2 * d)
  rw [logb_four_mul (by positivity)] at hd'
  have lg_le : logb 2 (2 * d) ≤ n + 2 * logb 2 (logb 2 m + 2) := by logs
  have lglg : logb 2 (logb 2 m + 2) ^ 2 ≤ 16 * (logb 2 m + 2) := by
    calc _ ≤ (2 / ((2 : ℕ) : ℝ)⁻¹ * (logb 2 m + 2) ^ ((2 : ℕ) : ℝ)⁻¹) ^ 2 := by
          gcongr
          · exact logb_nonneg one_lt_two (by linarith)
          · exact logb_le_rpow (by linarith) (by positivity)
      _ = _ := by rw [mul_pow, rpow_inv_natCast_pow (by positivity) two_ne_zero]; norm_num
  have square : logb 2 (2 * d) ^ 2 ≤ (2 * n ^ 2 + 256) * (logb 2 m + 1) := by
    nlinarith [sq_nonneg (n - 2 * logb 2 (logb 2 m + 2)), pow_le_pow_left₀ lg_d lg_le 2,
      mul_nonneg (sq_nonneg (n : ℝ)) lg_m]
  rw [pow_add]
  gcongr
  · linarith
  logs

/-- Proof of Theorem 40.3, Step 3: `D ≤ 4m²` and `m ≤ β`; so `D ≤ β⁴`. -/
private theorem rank_le_pow {m D : ℕ} {β : ℝ} (hD : D ≤ 4 * m ^ 2) (hβ : 2 ≤ β) (le : m ≤ β) : D ≤ β ^ 4 :=
  calc (D : ℝ) ≤ 2 ^ 2 * m ^ 2 := by exact_mod_cast hD
    _ ≤ β ^ 2 * β ^ 2 := by gcongr
    _ = _ := by ring

/-- Proof of Theorem 40.3, Step 3, in (a): the bound is at most `W β^C`. -/
private theorem exists_flag (C c : ℕ) :
    ∃ᵈ c' : ℕ, ∀ {m D d u j₀ : ℕ} {β : ℝ}, 1 ≤ m → 2 * m ≤ D → D ≤ 4 * m ^ 2 → 1 < d →
    d ≤ C * logb 2 (4 * m) ^ 2 → 1 ≤ u → 2 ^ j₀ < 4 * m ^ 2 → 2 ≤ β → m ≤ β →
    (D + d : ℝ) ^ (2 * logb 2 (2 * m)) * (∏ j ∈ range j₀, ((min D (2 ^ (j + 2) * u) : ℕ) + d : ℝ)) * β ^ c ≤
      (D : ℝ) ^ (2 * logb 2 m) * (∏ j ∈ range j₀, (min D (2 ^ (j + 2) * u) : ℕ)) * β ^ c' := by
  obtain ⟨k, one_add_le⟩ := exists_one_add_le C
  obtain ⟨C₂, prod_le⟩ := exists_prod_le C
  obtain ⟨l, le_pow⟩ := exists_le_pow C C₂
  refine ⟨8 + k + 2 * l + c, fun {m D d u j₀ β} hm hD hD' hd hd' hu hj hβ le => ?_⟩
  have one_le : (1 : ℝ) ≤ D := by exact_mod_cast (by omega : 1 ≤ D)
  have ratio : (1 + d / D : ℝ) ^ (2 * logb 2 (2 * m)) ≤ β ^ k := by
    refine le_trans ?_ ((one_add_le hm hD hd' hj).trans (pow_le_pow_left₀ two_pos.le hβ k))
    logs
  have product := (prod_le hm hD hd hd' hu hj).trans (le_pow hm hd hd')
  have factored : ∏ j ∈ range j₀, ((min D (2 ^ (j + 2) * u) : ℕ) + d : ℝ) =
      (∏ j ∈ range j₀, (min D (2 ^ (j + 2) * u) : ℕ)) *
        ∏ j ∈ range j₀, (1 + d / (min D (2 ^ (j + 2) * u) : ℕ) : ℝ) := by
    rw [Nat.cast_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun j _ => ?_
    have : (0 : ℝ) < (min D (2 ^ (j + 2) * u) : ℕ) := Nat.cast_pos.2 (lt_min (by omega) (by positivity))
    field_simp
  have D_le := rank_le_pow hD' hβ le
  have rank_le : (2 * m : ℝ) ≤ β ^ 2 := by rw [sq]; gcongr
  have front : (D : ℝ) ^ (2 * logb 2 (2 * m)) = D ^ (2 * logb 2 m) * D ^ 2 := by
    rw [Real.logb_two_mul (by positivity), mul_add, rpow_add (by positivity), mul_one, rpow_two, mul_comm]
  rw [factored, show (D + d : ℝ) = D * (1 + d / D) by field_simp, mul_rpow (by positivity) (by positivity), front]
  generalize ∏ j ∈ range j₀, min D (2 ^ (j + 2) * u) = P
  calc _ ≤ D ^ (2 * logb 2 m) * (β ^ 4) ^ 2 * β ^ k * (P * (β ^ 2) ^ l) * β ^ c := by
        gcongr
        exact product.trans (by gcongr)
    _ = _ := by ring

/-- Proof of Theorem 40.3, Step 3: the bound of Theorem 39.6 for rank `2m` in parts (a) and (b). -/
theorem exists_anySteps_le_flag (C : ℕ) : ∃ᵈ C' : ℕ, ∀ {m D u e β : ℕ} {μ : List ℕ}, 1 ≤ u → u ≤ m → 1 ≤ e → e ≤ m →
    2 * m ≤ D → D ≤ 4 * m ^ 2 → 2 ≤ β → m ≤ β → μ.length = Nat.clog 2 (2 * u * e) →
    (∀ j < μ.length, μ.getD j 0 ≤ 2 ^ (j + 1) * u) → anySteps C (2 * m) D μ 1 ≤
      (D : ℝ) ^ (2 * logb 2 m) * (∏ j ∈ Finset.range (Nat.clog 2 (2 * u * e)), (min D (2 ^ (j + 2) * u) : ℕ)) *
        β ^ C' := by
  obtain ⟨C₁, h₁⟩ := exists_anySteps_le C
  obtain ⟨c, hc⟩ := exists_flag C₁ 0
  refine ⟨c, fun {m D u e β μ} hu um he em hD hD' hβ le hl hμ => ?_⟩
  obtain ⟨d, hd, hd', h⟩ := h₁ (D := D) (β := 1) (W := fun j => min D (2 ^ (j + 2) * u)) (hu.trans um)
    fun j hj => min_le_min_left D (by have := hμ j hj; rw [pow_succ, mul_comm _ 2, mul_assoc]; omega)
  have hj := two_pow_clog_lt_sq hu um he em
  rw [hl, Nat.cast_one, one_pow, ← pow_zero (β : ℝ)] at h
  exact h.trans (hc (hu.trans um) hD hD' hd hd' hu hj (by exact_mod_cast hβ) (by exact_mod_cast le))

/-- Proof of Theorem 40.3, Step 3: the same in part (c). -/
theorem exists_anySteps_le_residue (C : ℕ) : ∃ᵈ C' : ℕ, ∀ {m D e β : ℕ} {μ : List ℕ}, 1 ≤ e → e ≤ m → 2 * m ≤ D →
    D ≤ 4 * m ^ 2 → 2 ≤ β → m ≤ β → μ.length = Nat.clog 2 (2 * e) →
    anySteps C (2 * m) D μ 1 ≤ (D : ℝ) ^ logb 2 (m ^ 2 * e) * β ^ C' := by
  obtain ⟨C₁, h₁⟩ := exists_anySteps_le C
  obtain ⟨c, hc⟩ := exists_residue C₁ 0
  refine ⟨16 + c, fun {m D e β μ} he em hD hD' hβ le hl => ?_⟩
  obtain ⟨d, -, hd', h⟩ := h₁ (D := D) (β := 1) (μ := μ) (W := fun _ => D) (he.trans em) fun _ _ => min_le_left ..
  have hj := two_pow_clog_lt le_rfl he
  rw [mul_one, mul_one, ← hl] at hj
  obtain ⟨-, bound, split⟩ := hc (β := β) he em hD hd' hj (by exact_mod_cast hβ)
  have D_le := rank_le_pow (β := β) hD' (mod_cast hβ) (mod_cast le)
  rw [Nat.cast_one, one_pow, ← pow_zero (β : ℝ)] at h
  calc _ ≤ D ^ logb 2 (m ^ 2 * e) * D ^ 4 * (β : ℝ) ^ c := h.trans (bound.trans_eq split)
    _ ≤ D ^ logb 2 (m ^ 2 * e) * (β ^ 4) ^ 4 * (β : ℝ) ^ c := by gcongr
    _ = _ := by ring

end QL.Exchange
