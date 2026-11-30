/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Chebyshev
import QL.Num.Special.Exp
import QL.Num.Special.Stirling
import QL.Num.Logs.Basic
import QL.Comb.Sequence

/-! # The primes between `x` and `2 x`: inequality (3.8) of Rosser and Schoenfeld

Chebyshev's combination of factorials gives the inequality for `2 x ≥ 144²`; below, the primes are counted. -/

public section

namespace Chebyshev

open Finset Real
open ArithmeticFunction hiding log
open scoped Nat

variable {x y z : ℝ}

/-! ## Factorials -/

/-- `log ⌊y⌋!` -/
private noncomputable def logFact (y : ℝ) : ℝ := log ⌊y⌋₊ !

private theorem log_factorial_eq {n N : ℕ} (le : n ≤ N) : log n ! = ∑ d ∈ Ioc 0 N, Λ d * (n / d : ℕ) :=
  calc log n ! = ∑ d ∈ Ioc 0 n, Λ d * (n / d : ℕ) := by
        rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta, ← prod_Ico_id_eq_factorial, Nat.cast_prod,
          log_prod fun d hd => mod_cast Nat.ne_zero_of_lt (mem_Ico.1 hd).1]
        rfl
    _ = _ := sum_subset (Ioc_subset_Ioc_right le) fun d hd out => by
        rw [Nat.div_eq_of_lt (by grind), Nat.cast_zero, mul_zero]

private theorem log_factorial_le {m : ℕ} (hm : 1 ≤ m) : log m ! ≤ m * log m - m + log m + 1 := by
  logs [factorial_le_stirling hm]

/-- A weak form of Stirling's formula. -/
private theorem abs_logFact_sub_le (hy : 1 ≤ y) : |logFact y - (y * log y - y)| ≤ log y + 1 := by
  have floor_ge : 1 ≤ ⌊y⌋₊ := Nat.le_floor (mod_cast hy)
  rw [logFact]
  refine abs_le.2 ⟨by logs [pow_div_factorial_le_exp y (by linarith) ⌊y⌋₊], ?_⟩
  have ratio : y - ⌊y⌋₊ ≤ y * (log y - log ⌊y⌋₊) := by logs [log_le_sub_one_of_pos (x := ⌊y⌋₊ / y) (by positivity)]
  logs [log_factorial_le floor_ge, log ⌊y⌋₊ ≤ log y]

/-! ## Chebyshev's combination -/

/-- `log (⌊y⌋! ⌊y/30⌋! / (⌊y/2⌋! ⌊y/3⌋! ⌊y/5⌋!))` -/
private noncomputable def cheb (y : ℝ) : ℝ :=
  logFact y - logFact (y / 2) - logFact (y / 3) - logFact (y / 5) + logFact (y / 30)

/-- The weight with which `Λ d` enters `cheb y`, for `u = ⌊y / d⌋`. -/
private def weight (u : ℕ) : ℤ := u - (u / 2 : ℕ) - (u / 3 : ℕ) - (u / 5 : ℕ) + (u / 30 : ℕ)

private theorem weight_nonneg (u : ℕ) : 0 ≤ weight u := by unfold weight; omega

private theorem weight_le_one (u : ℕ) : weight u ≤ 1 := by unfold weight; omega

private theorem weight_eq_one {u : ℕ} (one_le : 1 ≤ u) (lt : u < 6) : weight u = 1 := by unfold weight; omega

private theorem cheb_eq (y : ℝ) : cheb y = ∑ d ∈ Ioc 0 ⌊y⌋₊, Λ d * weight (⌊y⌋₊ / d) := by
  simp only [cheb, logFact, Nat.floor_div_ofNat, log_factorial_eq (Nat.div_le_self ..)]
  simp only [log_factorial_eq (le_refl ⌊y⌋₊), ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  simp only [weight, Int.cast_add, Int.cast_sub, Int.cast_natCast, Nat.div_div_eq_div_mul, mul_comm d]
  ring

private theorem cheb_le_psi (y : ℝ) : cheb y ≤ ψ y := by
  rw [cheb_eq, psi]
  exact sum_le_sum fun d _ => mul_le_of_le_one_right vonMangoldt_nonneg (mod_cast weight_le_one _)

private theorem theta_sub_eq (le : x ≤ y) : θ y - θ x = ∑ p ∈ Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, log p := by
  simp only [theta, sum_filter]
  rw [← sum_Ioc_consecutive _ (Nat.zero_le _) (Nat.floor_mono le), add_sub_cancel_left]

private theorem theta_sub_le_cheb (hy : 0 ≤ y) : θ y - θ (y / 6) ≤ cheb y := by
  rw [theta_sub_eq (by linarith), cheb_eq, Nat.floor_div_ofNat]
  calc _ = ∑ p ∈ Ioc (⌊y⌋₊ / 6) ⌊y⌋₊ with p.Prime, Λ p * weight (⌊y⌋₊ / p) := by
        refine sum_congr rfl fun p hp => ?_
        obtain ⟨mem, prime⟩ := mem_filter.1 hp
        rw [mem_Ioc] at mem
        rw [vonMangoldt_apply_prime prime, weight_eq_one (Nat.div_pos mem.2 prime.pos)
          ((Nat.div_lt_iff_lt_mul prime.pos).2 (by omega))]
        simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ((filter_subset ..).trans (Ioc_subset_Ioc_left (Nat.zero_le _)))
        fun _ _ _ => mul_nonneg vonMangoldt_nonneg (mod_cast weight_nonneg _)

/-- Chebyshev's constant `0.92129…` -/
private noncomputable def chebConst : ℝ := log 2 / 2 + log 3 / 3 + log 5 / 5 - log 30 / 30

private theorem le_chebConst : 0.919 ≤ chebConst := by
  unfold chebConst
  interval

private theorem abs_cheb_sub_le (hy : 30 ≤ y) (le : y ≤ z) : |cheb y - chebConst * y| ≤ 5 * (log z + 1) := by
  have part {k : ℝ} (one_le : 1 ≤ k) (k_le : k ≤ 30) :
      |logFact (y / k) - (y / k * (log y - log k) - y / k)| ≤ log z + 1 := by
    rw [← log_div (by positivity) (by positivity)]
    refine (abs_logFact_sub_le ((one_le_div (by linarith)).2 (by linarith))).trans ?_
    gcongr
    exact (div_le_self (by linarith) one_le).trans le
  have one := abs_le.1 (part (k := 1) le_rfl (by norm_num))
  have two := abs_le.1 (part (k := 2) (by norm_num) (by norm_num))
  have three := abs_le.1 (part (k := 3) (by norm_num) (by norm_num))
  have five := abs_le.1 (part (k := 5) (by norm_num) (by norm_num))
  have thirty := abs_le.1 (part (k := 30) (by norm_num) le_rfl)
  rw [div_one, log_one] at one
  rw [cheb, chebConst, abs_le]
  constructor <;> linarith [one.1, one.2, two.1, two.2, three.1, three.2, five.1, five.2, thirty.1, thirty.2]

/-! ## Large `x` -/

private theorem psi_le_mul (hy : 0 ≤ y) : ψ y ≤ 2.86 * y := by
  rcases le_total y 1 with small | large
  · rw [psi_eq_zero_of_le_one small]
    positivity
  have log_le : log y ≤ 0.736 * √y := by logs
  calc ψ y ≤ log 4 * y + 2 * √y * log y := psi_le large
    _ ≤ 1.387 * y + 2 * √y * (0.736 * √y) := by gcongr; interval
    _ ≤ _ := by logs

/-- The higher powers of primes. -/
private theorem psi_sub_theta_le_root (hz : 144 ≤ √z) : ψ z - θ z ≤ 4.01 * √z := by
  have z_pos : 0 < z := sqrt_pos.1 (by linarith)
  have second : z ^ (2 : ℝ)⁻¹ = √z := by rw [sqrt_eq_rpow, one_div]
  have third : z ^ (3 : ℝ)⁻¹ ≤ √z / 5 := by logs
  have fifth : z ^ (5 : ℝ)⁻¹ ≤ √z / 5 := by logs
  linarith [psi_sub_theta_le_psi_add_psi_add_psi z, psi_le_mul (rpow_nonneg z_pos.le 2⁻¹),
    psi_le_mul (rpow_nonneg z_pos.le 3⁻¹), psi_le_mul (rpow_nonneg z_pos.le 5⁻¹)]

private theorem log_add_one_le (hz : 144 ≤ √z) : log z + 1 ≤ 0.077 * √z := by
  logs [log_le_sub_one_of_pos (show 0 < √z / 2 ^ 7 by positivity)]

private theorem le_theta_sub (hx : 144 ^ 2 ≤ 2 * x) : 0.65 * x ≤ θ (2 * x) - θ x := by
  have root_ge : 144 ≤ √(2 * x) := le_sqrt_of_sq_le hx
  have root_le : 144 * √(2 * x) ≤ 2 * x := by logs
  have four : log 4 * (x / 6 / 6) ≤ 1.387 * (x / 6 / 6) := by logs
  have const : 0.919 * x ≤ chebConst * x := by gcongr; exacts [by linarith, le_chebConst]
  linarith [cheb_le_psi (2 * x), psi_sub_theta_le_root root_ge, log_add_one_le root_ge,
    theta_sub_le_cheb (y := x) (by linarith), theta_sub_le_cheb (y := x / 6) (by linarith),
    theta_le_log4_mul_x (x := x / 6 / 6) (by linarith),
    (abs_le.1 (abs_cheb_sub_le (y := 2 * x) (by linarith) le_rfl)).1,
    (abs_le.1 (abs_cheb_sub_le (y := x) (z := 2 * x) (by linarith) (by linarith))).2,
    (abs_le.1 (abs_cheb_sub_le (y := x / 6) (z := 2 * x) (by linarith) (by linarith))).2]

private theorem lt_card_of_large (hx : 144 ^ 2 ≤ 2 * x) : 3 * x / (5 * log x) < #{p ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ | p.Prime} := by
  have log_pos : 0 < log x := by logs
  have log_le : log (2 * x) ≤ 14 / 13 * log x := by logs
  have theta_le : θ (2 * x) - θ x ≤ #{p ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ | p.Prime} * (14 / 13 * log x) := by
    rw [theta_sub_eq (by linarith), ← nsmul_eq_mul]
    refine sum_le_card_nsmul _ _ _ fun p hp => le_trans ?_ log_le
    obtain ⟨mem, prime⟩ := mem_filter.1 hp
    exact log_le_log (mod_cast prime.pos) ((Nat.le_floor_iff (by linarith)).1 (mem_Ioc.1 mem).2)
  rw [div_lt_iff₀ (by positivity)]
  linarith [le_theta_sub hx]

/-! ## Small `x` -/

/-- `c` and the number of `p` in `(l, l + n]` that are coprime to `F`. -/
private def countCoprime (F l n : ℕ) : (c : ℕ) → ℕ :=
  n.rec id fun i ih c => QL.strict (bif ((l.add i.succ).gcd F).beq 1 then c.succ else c) ih

private theorem countCoprime_eq (F l n c : ℕ) :
    countCoprime F l n c = c + #{p ∈ Ioc l (l + n) | p.Coprime F} := by
  induction n generalizing c with
  | zero => simp [countCoprime]
  | succ n ih =>
    refine (QL.strict_eq ..).trans ((ih _).trans ?_)
    rw [← add_assoc, ← insert_Ioc_right_eq_Ioc_add_one (by omega), filter_insert, Nat.add_eq, Nat.succ_eq_add_one n,
      ← add_assoc]
    split_ifs with coprime
    · rw [card_insert_of_notMem (by simp), coprime.gcd_eq_one]
      exact Nat.succ_add_eq_add_succ ..
    · rw [Bool.eq_false_iff.2 (mt Nat.eq_of_beq_eq_true coprime), Bool.cond_false]

/-- The numbers `x` with `a ≤ 2 x < b` share `c` primes of `(x, 2 x]`, and `exp (3 b) ≤ (a / 2) ^ (10 c)`. -/
private def Covers (a b : ℕ) : Prop :=
  let c := #{p ∈ Ioc ((b - 1) / 2) a | p.Coprime a.sqrt !}
  68 ^ (3 * b) * 2 ^ (10 * c) ≤ 25 ^ (3 * b) * a ^ (10 * c)

private instance (a b : ℕ) : Decidable (Covers a b) :=
  decidable_of_bool (QL.strict a.sqrt ! fun F => QL.strict ((b - 1) / 2) fun l => QL.strict (countCoprime F l (a - l) 0)
    fun c => (68 ^ (3 * b) * 2 ^ (10 * c)).ble (25 ^ (3 * b) * a ^ (10 * c))) <| by
    have ends : Ioc ((b - 1) / 2) ((b - 1) / 2 + (a - (b - 1) / 2)) = Ioc ((b - 1) / 2) a := by ext; simp; omega
    simp only [QL.strict_eq, countCoprime_eq, zero_add, Nat.ble_eq, Covers, ends]

private theorem Covers.lt_card {a b : ℕ} (h : Covers a b) (ha : 3 ≤ a) (le : a ≤ 2 * x) (lt : 2 * x < b) :
    3 * x / (5 * log x) < #{p ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ | p.Prime} := by
  have a_ge : (3 : ℝ) ≤ a := mod_cast ha
  have lt' : a < b := mod_cast le.trans_lt lt
  have lower : 2 * ⌊x⌋₊ < b := mod_cast (by linarith [Nat.floor_le (show 0 ≤ x by linarith)] : (2 * ⌊x⌋₊ : ℝ) < b)
  have upper : a ≤ ⌊2 * x⌋₊ := Nat.le_floor le
  unfold Covers at h
  set c := #{p ∈ Ioc ((b - 1) / 2) a | p.Coprime a.sqrt !}
  have shared : c ≤ #{p ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ | p.Prime} := card_le_card fun p hp => by
    simp only [mem_filter, mem_Ioc] at hp ⊢
    refine ⟨by omega, Nat.prime_def_le_sqrt.2 ⟨by omega, fun m two le dvd => ?_⟩⟩
    have := Nat.eq_one_of_dvd_coprimes hp.2 dvd (Nat.dvd_factorial (by omega) (le.trans (Nat.sqrt_le_sqrt hp.1.2)))
    omega
  have exp_le : exp (3 * b : ℕ) ≤ x ^ (10 * c) :=
    calc exp (3 * b : ℕ) ≤ (68 / 25) ^ (3 * b) := exp_natCast_le_pow (by norm_num) _
      _ ≤ (a / 2) ^ (10 * c) := by
        rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity), mul_comm (_ ^ (10 * c))]
        exact_mod_cast h
      _ ≤ _ := by gcongr; linarith
  exact lt_of_lt_of_le (by logs [0 < log x]) (Nat.cast_le.2 shared)

/-- The ends of the intervals for `2 x`. -/
private def ends : ℕ → ℕ
  | 0 => 41
  | i + 1 => ends i + 1 + (ends i / 5 - 10)

private theorem covers_ends : 144 ^ 2 ≤ ends 58 ∧ ∀ i < 58, 3 ≤ ends i ∧ Covers (ends i) (ends (i + 1)) := by
  decide +kernel

private theorem lt_card_of_small (hx : 41 ≤ 2 * x) (lt : 2 * x < ends 58) :
    3 * x / (5 * log x) < #{p ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ | p.Prime} := by
  obtain ⟨i, hi, le, lt⟩ := Nat.exists_lt_not_and_succ (p := fun i => 2 * x < ends i) (not_lt.2 hx) lt
  exact (covers_ends.2 i hi).2.lt_card (covers_ends.2 i hi).1 (not_lt.1 le) lt

/-- [RS62] (3.8): `3 x / (5 log x) < π(2 x) - π(x)` for `x ≥ 20½`. -/
theorem lt_card_primes {x : ℝ} (hx : 20.5 ≤ x) :
    3 * x / (5 * log x) < #{p ∈ Ioc ⌊x⌋₊ ⌊2 * x⌋₊ | p.Prime} := by
  rcases le_or_gt (144 ^ 2) (2 * x) with large | small
  · exact lt_card_of_large large
  · exact lt_card_of_small (by linarith) (small.trans_le (mod_cast covers_ends.1))

end Chebyshev
