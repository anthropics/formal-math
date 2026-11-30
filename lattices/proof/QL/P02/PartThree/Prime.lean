/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Three.Lwe
public import QL.Run.Texts.Draw
import QL.Algo.Num.AKS.Random
import QL.Num.Prime.Between
import QL.Num.Special.Exp
import QL.Num.Logs.Basic
import QL.Num.Rat.Root
public import PaperDetails.P02.GapRank

/-! # Paper 2, proof of Corollary 18.2: the choice of the prime, and the last sentence -/

public section

namespace QL.P02

open Real Alg

/-- A prime in the interval `[3.5, 7] γ m^(3/2)`. -/
structure GapPrime (m : ℕ) (γ : ℚ) (q : ℕ) : Prop where
  prime : q.Prime
  lower : 3.5 * γ * (m : ℝ) ^ (3 / 2 : ℝ) ≤ q
  upper : q ≤ 7 * γ * (m : ℝ) ^ (3 / 2 : ℝ)

variable {n m : ℕ} {γ : ℚ}

/-! ## The interval -/

private theorem left_end_sq (m : ℕ) (γ : ℚ) :
    (3.5 * γ * (m : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = ((12.25 * γ ^ 2 * m ^ 3 : ℚ) : ℝ) := by
  rw [mul_pow, mul_pow, ← rpow_mul_natCast m.cast_nonneg]
  norm_num

section
variable (hγ : 0 ≤ γ)
include hγ

private theorem primeBase_eq : primeBase m γ = ⌊3.5 * γ * (m : ℝ) ^ (3 / 2 : ℝ)⌋₊ := by
  rw [← sqrt_sq (x := 3.5 * γ * (m : ℝ) ^ (3 / 2 : ℝ)) (by positivity), left_end_sq, natFloor_sqrt, Rat.natFloor_cast,
    primeBase]

/-- The integers that are drawn are those of the interval `[3.5, 7] γ m^(3/2)`: the right end. -/
private theorem primeHigh_eq : primeHigh m γ = ⌊2 * (3.5 * γ * (m : ℝ) ^ (3 / 2 : ℝ))⌋₊ :=
  (primeBase_eq (by positivity)).trans (by push_cast; ring_nf)

/-- The left end. -/
private theorem primeLow_eq : primeLow m γ = ⌈3.5 * γ * (m : ℝ) ^ (3 / 2 : ℝ)⌉₊ := by
  have test : 12.25 * γ ^ 2 * m ^ 3 ≤ primeBase m γ ^ 2 ↔ 3.5 * γ * (m : ℝ) ^ (3 / 2 : ℝ) ≤ primeBase m γ := by
    rw [← pow_le_pow_iff_left₀ (b := (primeBase m γ : ℝ)) (by positivity) (by positivity) two_ne_zero, left_end_sq]
    norm_cast
  rw [primeLow, if_congr test rfl rfl, primeBase_eq hγ]
  split_ifs with integral
  · exact (Nat.floor_le_ceil _).antisymm (Nat.ceil_le.2 integral)
  · exact (Nat.lt_ceil.2 (not_le.1 integral)).nat_succ_le.antisymm (Nat.ceil_le_floor_add_one _)

end

private theorem primeLow_le_primeHigh (hm : 1 ≤ m) (hγ : 1 ≤ γ) : primeLow m γ ≤ primeHigh m γ := by
  have one_le : 1 ≤ 3.5 * γ * (m : ℝ) ^ (3 / 2 : ℝ) := by logs
  rw [primeLow_eq (by positivity), primeHigh_eq (by positivity)]
  exact Nat.le_floor (by linarith [Nat.ceil_lt_add_one (zero_le_one.trans one_le)])

/-! ## The choice of the prime -/

theorem sure_pickPrime (hm : 1 ≤ m) (hγ : 1 ≤ γ) {ans} :
    (pickPrime n m γ).Sure ans fun o => ∀ q ∈ o, GapPrime m γ q := by
  have nonempty := primeLow_le_primeHigh hm hγ
  rintro _ out q rfl
  obtain ⟨prime, a, drawn, rfl⟩ := AKS.out_primeTry (out_tries out)
  have a_lt : a < primeHigh m γ + 1 - primeLow m γ := Draw.sure_unif (by omega) a drawn
  have lower : primeLow m γ ≤ primeLow m γ + a := le_self_add
  have upper : primeLow m γ + a ≤ primeHigh m γ := by omega
  rw [primeHigh_eq (by positivity), Nat.le_floor_iff (by positivity)] at upper
  exact ⟨prime, Nat.ceil_le.1 (primeLow_eq (by positivity) ▸ lower), upper.trans_eq (by ring)⟩

private theorem log_left_end_le (hm : 50 ≤ m) (hγ : 1 ≤ γ) (hγ' : γ ≤ 1.1 ^ m) :
    log (3.5 * γ * (m : ℝ) ^ (3 / 2 : ℝ)) ≤ m := by
  logs [log m ≤ m / 10]

private theorem error_le (hm : 50 ≤ m) : 1 / (2 * m : ℝ) + 2⁻¹ ^ m ≤ 0.55 / m := by
  logs [(2⁻¹ : ℝ) ^ m ≤ 0.05 / m]

/-- The primes are a fraction of at least `1/(2m) + 2^(-m)` of the integers of the interval, as «the interval contains
more than `3x / (5 ln x)` primes for `x = 3.5 γ m^(3/2)`». -/
private theorem density (hm : 50 ≤ m) (hγ : 1 ≤ γ) (hγ' : γ ≤ 1.1 ^ m) :
    (1 / (2 * m) + 2⁻¹ ^ m) * (primeHigh m γ + 1 - primeLow m γ : ℕ) ≤
      (((Finset.Ioc (primeBase m γ) (primeHigh m γ)).filter Nat.Prime).card : ℝ) := by
  have log_le := log_left_end_le hm hγ hγ'
  have x_ge : 3.5 * 1 * 50 ≤ 3.5 * γ * (m : ℝ) ^ (3 / 2 : ℝ) := by logs
  rw [Nat.cast_sub (le_add_right (primeLow_le_primeHigh (by omega) hγ)), primeBase_eq (by positivity),
    primeLow_eq (by positivity), primeHigh_eq (by positivity)]
  generalize 3.5 * γ * (m : ℝ) ^ (3 / 2 : ℝ) = x at *
  calc _ ≤ (1 / (2 * m) + 2⁻¹ ^ m) * (12 / 11 * x) := by
        gcongr
        push_cast
        linarith [Nat.le_ceil x, Nat.floor_le (show 0 ≤ 2 * x by linarith)]
    _ ≤ 0.55 / m * (12 / 11 * x) := by grw [error_le hm]
    _ = 3 * x / (5 * m) := by ring
    _ ≤ 3 * x / (5 * log x) := by
        have := log_pos (show 1 < x by linarith)
        gcongr
    _ ≤ _ := (Chebyshev.lt_card_primes (by linarith)).le

private theorem le_pr_prime (hm : 50 ≤ m) (hγ : 1 ≤ γ) (hγ' : γ ≤ 1.1 ^ m) :
    1 / (2 * m) ≤ (Draw.unifApx (primeHigh m γ + 1 - primeLow m γ) m).prob {a | (primeLow m γ + a).Prime} := by
  have dense := density hm hγ hγ'
  have ends := primeLow_le_primeHigh (by omega : 1 ≤ m) hγ
  have left : primeLow m γ ≤ primeBase m γ + 1 := by
    rw [primeLow_eq (by positivity), primeBase_eq (by positivity)]
    exact Nat.ceil_le_floor_add_one _
  generalize primeBase m γ = x, primeLow m γ = lo, primeHigh m γ = hi at *
  have nonempty : 1 ≤ hi + 1 - lo := by omega
  have share : 1 / (2 * m) + 2⁻¹ ^ m ≤ (uniformBelow (hi + 1 - lo)).prob {a | (lo + a).Prime} :=
    ((le_div_iff₀ (mod_cast nonempty)).2 dense).trans (AKS.card_div_le_pr_prime nonempty (by omega) (by omega))
  have near := (PMF.tv_comm ..).trans_le (Draw.tv_unifApx nonempty m)
  linarith [share.trans ((PMF.pr_le_add_tv ..).trans (add_le_add_right near _))]

theorem prob_pickPrime (hm : 50 ≤ m) (hγ : 1 ≤ γ) (hγ' : γ ≤ 1.1 ^ m) :
    (pickPrime n m γ).prob .fair (· = none) ≤ .ofReal (4⁻¹ ^ n) := by
  have share_le : 1 / (2 * m : ℝ) ≤ 1 := by logs
  refine (prob_tries (AKS.prob_primeTry (Draw.dist_unif _ m) (le_pr_prime hm hγ hγ'))).trans ?_
  rw [← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal ((one_sub_pow_le_half_pow (k := 2 * n) share_le (le_of_eq ?_)).trans_eq ?_)
  · push_cast
    field
  · rw [pow_mul]
    norm_num

theorem brisk_pickPrime {Γ : Ctx} {n m : Γ.ι → ℕ} {γ : Γ.ι → ℚ} (hn : PolyU Γ n) (hm : PolyU Γ m) (hγ : Poly Γ γ) :
    Brisk Γ (fun _ => ⊤) fun i => pickPrime (n i) (m i) (γ i) := by
  have base : Poly Γ fun i => primeBase (m i) (γ i) := by poly [primeBase]
  have low : Poly Γ fun i => primeLow (m i) (γ i) := by poly [primeLow]
  have high : Poly Γ fun i => primeHigh (m i) (γ i) := by poly [primeHigh, primeBase]
  exact .tries (by poly) (by poly)

/-! ## The last sentence -/

/-- The conditions on `m` hold if `m ≥ 4 (a + 2) n` is large: `(7 γ m^(3/2))^(n/m) ≤ m^(1/4) ≤ 0.2 √m`. -/
theorem gap_conditions {a : ℕ} (hn : 2 ≤ n) (le : 4 * (a + 2) * n ≤ m) (hm : 625 ≤ m) (hγ : 1 ≤ γ) (hγ' : γ ≤ n ^ a) :
    γ ≤ 1.1 ^ m ∧ (7 * γ * m ^ (3 / 2 : ℝ)) ^ (n / m : ℝ) ≤ 0.2 * √m := by
  constructor
  · logs [log n ≤ 4 * log 1.1 * n]
  have base_le : 7 * γ * (m : ℝ) ^ (3 / 2 : ℝ) ≤ m ^ (a + 2 : ℝ) := by logs [n ≤ m, γ ≤ m ^ a]
  have exponent_le : (a + 2 : ℝ) * (n / m) ≤ 1 / 4 := by logs
  calc (7 * γ * m ^ (3 / 2 : ℝ)) ^ (n / m : ℝ) ≤ ((m : ℝ) ^ (a + 2 : ℝ)) ^ (n / m : ℝ) := by gcongr
    _ = (m : ℝ) ^ ((a + 2 : ℝ) * (n / m)) := (rpow_mul m.cast_nonneg ..).symm
    _ ≤ (m : ℝ) ^ (1 / 4 : ℝ) := by gcongr; num
    _ ≤ 0.2 * √m := by logs

/-- For `m = 4 (a + 2) n` and `n ≥ n₀(a) = 49 (4 (a + 2))³`: `(7 γ m^(3/2))^(n/m) ≤ n^(1/4) ≤ 0.2 √m`. -/
theorem gap_quarter {a : ℕ} (hn : 49 * (4 * (a + 2)) ^ 3 ≤ n) (hm : m = 4 * (a + 2) * n) (hγ : 1 ≤ γ)
    (hγ' : γ ≤ n ^ a) :
    (7 * γ * m ^ (3 / 2 : ℝ)) ^ (n / m : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) ∧ (n : ℝ) ^ (1 / 4 : ℝ) ≤ 0.2 * √m := by
  have n_ge : 16 ≤ n := by logs
  have base_le : 7 * γ * (m : ℝ) ^ (3 / 2 : ℝ) ≤ n ^ (a + 2 : ℝ) := by logs
  constructor
  · calc (7 * γ * m ^ (3 / 2 : ℝ)) ^ (n / m : ℝ) ≤ ((n : ℝ) ^ (a + 2 : ℝ)) ^ (n / m : ℝ) := by gcongr
      _ = (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [← rpow_mul n.cast_nonneg, hm]
          congr 1
          push_cast
          field_simp
  · logs [8 * n ≤ m]

/-- The last sentence of Corollary 18.2: `m = 4 (a + 2) n` for `n ≥ n₀(a)`, a larger multiple of `n` otherwise. -/
theorem gap_linear (a : ℕ) : ∃ n₀ M : ℕ, ∀ n : ℕ, 2 ≤ n → let m := gapRank a n₀ M n; max n 50 ≤ m ∧ m ≤ M * n ∧
    ∀ γ : ℚ, 1 ≤ γ → γ ≤ n ^ a → γ ≤ 1.1 ^ m ∧ (7 * γ * m ^ (3 / 2 : ℝ)) ^ (n / m : ℝ) ≤ 0.2 * √m := by
  refine ⟨49 * (4 * (a + 2)) ^ 3, 4 * (a + 2) + 313, fun n hn => ?_⟩
  simp only [gapRank]
  split_ifs with large
  · have n_ge : 79 ≤ n := le_trans (by nlinarith [Nat.pow_le_pow_left (by omega : 8 ≤ 4 * (a + 2)) 3]) large
    refine ⟨max_le (by nlinarith) (by nlinarith), by nlinarith, fun γ hγ hγ' => ⟨?_, ?_⟩⟩
    · exact (gap_conditions hn le_rfl (by nlinarith) hγ hγ').1
    · exact (gap_quarter large rfl hγ hγ').1.trans (gap_quarter large rfl hγ hγ').2
  · exact ⟨max_le (by nlinarith) (by nlinarith), le_rfl, fun _ => gap_conditions hn (by nlinarith) (by nlinarith)⟩

/-- For `m = O(n)` the approximation factor is `O(n^(3/2) √(log n) γ)`. -/
theorem gap_factor_le {M : ℕ} (c : ℕ) (hn : 2 ≤ n) (hm : 1 ≤ m) (le : m ≤ M * n) :
    c * n * √(m * log m) ≤ (c * (2 * M) : ℕ) * (n : ℝ) ^ (3 / 2 : ℝ) * √(log n) := by
  have M_ge : 1 ≤ M := Nat.pos_of_mul_pos_right (hm.trans le)
  have log_le : log m ≤ 4 * M * log n := by logs [log m ≤ M + log n, 1 / 2 ≤ log n]
  logs

end QL.P02
