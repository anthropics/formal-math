/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.MLWE.Data
import QL.Analysis.Growth.Tactic
import QL.Lattice.Smoothing.Moment
import QL.Num.Logs.Basic
import QL.Analysis.Asymp.Tactic.Rules
import QL.P01.Exact.Numbers
import QL.Lattice.Gauss.Tail.Moments
import QL.NumberField.Cyclo.Divisors
import QL.Gauss.Int.Tail
public import PaperDetails.Common.Laws

/-! # Ratios `σ/q` and moduli: Corollary 12.10, Remarks 12.11 and 12.12, the numbers of Theorem 9.1 -/

public section

namespace QL.MLWE

open Real

@[sign] private theorem ten_le_tZero (n : ℕ) : 10 ≤ tZero n := by
  unfold tZero
  linarith [log_natCast_nonneg n]

/-! ## Corollary 12.10 -/

section Rates

variable {l q d c : ℕ} {γ₀ η a : ℝ}

private theorem add_pred_mul (hc : 2 ≤ c) : d + (c - 1) * d = c * d := by
  rw [add_comm, ← add_one_mul, Nat.sub_add_cancel (by omega)]

private theorem cast_add_pred_mul (hc : 2 ≤ c) : (d : ℝ) + ((c - 1) * d : ℕ) = c * d := by
  exact_mod_cast add_pred_mul hc

section Theta

variable {n : ℕ} {θ : ℝ} (hθ : 1 ≤ θ) (hq : 2 ≤ q)
include hθ hq

/-- Proof of 12.10 (a), with any number `θ ≥ 1` in place of `θ_q`. -/
theorem mul_pow_le_rpow (hd : 1 ≤ d) (hc : 2 ≤ c) (h : θ * tZero n ^ c ≤ √q) :
    θ * tZero n ^ (d + (c - 1) * d) ≤ (q : ℝ) ^ ((d * ((c - 1) * d : ℕ) : ℝ) / (d + ((c - 1) * d : ℕ))) := by
  have hc' : (2 : ℝ) ≤ c := mod_cast hc
  have exponent : (d * ((c - 1) * d : ℕ) : ℝ) / (d + ((c - 1) * d : ℕ)) = d * (c - 1) / c := by
    rw [cast_add_pred_mul hc, Nat.cast_mul, Nat.cast_pred (by omega)]
    field_simp
  have half : (d / 2 : ℝ) ≤ d * (c - 1) / c := by
    rw [div_le_div_iff₀ two_pos (by positivity), mul_assoc]
    gcongr
    linarith
  calc _ ≤ θ ^ d * tZero n ^ (c * d) := by rw [add_pred_mul hc]; logs
    _ ≤ (q : ℝ) ^ (d / 2 : ℝ) := by logs
    _ ≤ _ := rpow_le_rpow_of_exponent_le (mod_cast one_le_two.trans hq) (half.trans_eq exponent.symm)

/-- Proof of 12.10 (b), with any number `θ ≥ 1` in place of `θ_q`. -/
theorem le_mul_log_div (h : θ * tZero n ^ c ≤ √q) (hqa : (q : ℝ) ≤ (n : ℝ) ^ a) (ha : 0 < a) :
    (c : ℝ) ≤ a * log n / 6 := by
  have hn : (2 : ℝ) ≤ n := by
    by_contra! lt
    have : (n : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast lt)
    linarith [rpow_le_one n.cast_nonneg this ha.le, show (2 : ℝ) ≤ q by exact_mod_cast hq]
  have tZero_large : 26 < tZero n := by logs [tZero]
  have exp_three : exp 3 < 26 := by interval
  have chain : exp (6 * c) ≤ (n : ℝ) ^ a :=
    calc exp (6 * c) ≤ tZero n ^ (2 * c) := by logs [exp_three.trans tZero_large]
      _ ≤ q := by logs
      _ ≤ _ := hqa
  logs

/-- Proof of 12.10 (c), third case, with any number `θ ≥ 1` in place of `θ_q`. -/
theorem rpow_inv_mul_sqrt_le (hc : 2 ≤ c) (hl : (c : ℝ) ≤ a * log n / 6) (h : √q < θ * tZero n ^ (c + 1)) :
    (q : ℝ) ^ (c : ℝ)⁻¹ * √(c * d) ≤ θ * tZero n ^ 3 * ((√6)⁻¹ * √(a * d * log n)) := by
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have ht := (ten_le_tZero n).trans' (by norm_num : (1 : ℝ) ≤ 10)
  generalize tZero n = t at *
  refine mul_le_mul (le_of_lt ?_) ?_ (by positivity) (by positivity)
  · calc _ < θ ^ (2 / c : ℝ) * t ^ (2 + 2 / c : ℝ) := by logs
      _ ≤ θ * t ^ 3 := by logs
  · rw [← sqrt_inv, ← sqrt_mul (by positivity)]
    exact sqrt_le_sqrt (by nlinarith [d.cast_nonneg (α := ℝ)])

end Theta

/-- Proof of Corollary 12.10 (a): (Large modulus); `n = 2^l`, `c` is the paper's `c'`, and `ω = 1`. -/
theorem largeModulus_of_le (hd : 1 ≤ d) (hq : 2 ≤ q) (hc : 2 ≤ c)
    (h : thetaQ (2 ^ l) q * tZero (2 ^ l) ^ c ≤ √q) : LargeModulus (2 ^ l) q d ((c - 1) * d) 1 (tZero (2 ^ l)) := by
  rw [LargeModulus, div_one]
  exact mul_pow_le_rpow (one_le_thetaQ (by omega)) hq hd hc h

/-- Proof of Corollary 12.10 (a): the bound in (Small ratio) for `m = (c' - 1) d`. -/
theorem smallRate_bound {n m : ℕ} (hd : 1 ≤ d) (hc : 2 ≤ c) (hm : m = (c - 1) * d) :
    (q : ℝ) ^ (-(d : ℝ) / (d + m)) / (2 ^ η * γ₀ * √((d + m) * n)) =
      (q : ℝ) ^ (-1 / (c : ℝ)) / (2 ^ η * γ₀ * √(c * d * n)) := by
  have : (d : ℝ) ≠ 0 := by positivity
  rw [hm, cast_add_pred_mul hc, neg_div, neg_div, mul_comm (c : ℝ), div_mul_cancel_left₀ this, one_div]

/-- Proof of Corollary 12.10 (b), for `θ_q`. -/
theorem le_log_of_le (hq : 2 ≤ q) (h : thetaQ (2 ^ l) q * tZero (2 ^ l) ^ c ≤ √q) (ha : 0 < a)
    (hqa : (q : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) ^ a) : (c : ℝ) ≤ a * log (2 ^ l : ℕ) / 6 :=
  le_mul_log_div (one_le_thetaQ (by omega)) hq h hqa ha

section Cases

variable {n : ℝ} (hn : 1 ≤ n) (hγ : 1 < γ₀)
include hn hγ

/-- Proof of Corollary 12.10 (c), second case, for `η = 1`. -/
private theorem rpow_le_of_ceil {ε : ℝ} (hd : 1 ≤ d) (hq : 2 ≤ q) (ha : 0 < a) (hε : 0 < ε) (hc : c = ⌈a / ε⌉₊ + 1)
    (hqa : q ≤ n ^ a) (factor : 4 * γ₀ ^ 2 * c * d ≤ n ^ (2 * ε ^ 2 / (a + ε))) :
    n ^ (-1 / 2 - ε) ≤ (q : ℝ) ^ (-1 / (c : ℝ)) / (2 * γ₀ * √(c * d * n)) := by
  have le_c : a / ε + 1 ≤ c := by
    rw [hc, Nat.cast_add_one]
    linarith [Nat.le_ceil (a / ε)]
  have c_pos : (0 : ℝ) < c := le_c.trans_lt' (by positivity)
  have modulus : n ^ (-a / c) ≤ (q : ℝ) ^ (-1 / (c : ℝ)) := by
    rw [show -a / c = a * (-1 / c) by ring, rpow_mul (by positivity)]
    exact rpow_le_rpow_of_nonpos (by positivity) hqa (by rw [neg_div, neg_nonpos]; positivity)
  have exponent : ε ^ 2 / (a + ε) ≤ ε - a / c :=
    calc _ = ε - a / (a / ε + 1) := by field
      _ ≤ _ := by gcongr
  have root : 2 * γ₀ * √(c * d) ≤ n ^ (ε ^ 2 / (a + ε)) := by logs
  calc n ^ (-1 / 2 - ε) = n ^ (-a / c) / (n ^ (ε - a / c) * √n) := by
        rw [sqrt_eq_rpow, ← rpow_add (by positivity), ← rpow_sub (by positivity)]
        ring_nf
    _ ≤ n ^ (-a / c) / (2 * γ₀ * √(c * d) * √n) := by
        gcongr
        exact root.trans (rpow_le_rpow_of_exponent_le hn exponent)
    _ ≤ _ := by rw [mul_assoc, ← sqrt_mul (by positivity)]; gcongr

/-- Proof of Corollary 12.10 (c), third case, for `η = 1`, from the bound for `q^(1/c') √(c' d)`. -/
private theorem div_le_of_largest {x L : ℝ} (hd : 1 ≤ d) (hq : 2 ≤ q) (hc : 2 ≤ c) (hx : 0 < x) (hL : 0 < L)
    (bound : (q : ℝ) ^ (c : ℝ)⁻¹ * √(c * d) ≤ x * ((√6)⁻¹ * L)) :
    (√n)⁻¹ / (γ₀ * x * L) ≤ (q : ℝ) ^ (-1 / (c : ℝ)) / (2 * γ₀ * √(c * d * n)) := by
  have lt_one : 2 * (√6)⁻¹ < 1 := by interval
  have display : 2 * γ₀ * (q : ℝ) ^ (c : ℝ)⁻¹ * √(c * d * n) ≤ 2 * (√6)⁻¹ * (γ₀ * x * L * √n) :=
    calc _ = 2 * γ₀ * √n * ((q : ℝ) ^ (c : ℝ)⁻¹ * √(c * d)) := by rw [sqrt_mul (by positivity)]; ring
      _ ≤ 2 * γ₀ * √n * (x * ((√6)⁻¹ * L)) := by gcongr
      _ = _ := by ring
  calc (√n)⁻¹ / (γ₀ * x * L) = (γ₀ * x * L * √n)⁻¹ := by field
    _ ≤ (2 * γ₀ * (q : ℝ) ^ (c : ℝ)⁻¹ * √(c * d * n))⁻¹ := by
        gcongr ?_⁻¹
        exact display.trans (mul_le_of_le_one_left (by positivity) lt_one.le)
    _ = _ := by
        rw [neg_div, one_div, rpow_neg (by positivity)]
        field

end Cases

/-- Proof of Corollary 12.10 (c), for the ratio `r = α_e` and the bound of part (a). -/
theorem smallRate_of_cases {r : ℝ} (hd : 1 ≤ d) (hq : 2 ≤ q) (hc : 2 ≤ c) (hγ : 1 < γ₀) (hη1 : η ≤ 1)
    (h : thetaQ (2 ^ l) q * tZero (2 ^ l) ^ c ≤ √q) (ha : 0 < a) (hqa : (q : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) ^ a)
    (cases : (c = 2 ∧ r ≤ (√(8 * γ₀ ^ 2 * d * (2 ^ l : ℕ) * q))⁻¹) ∨
      (∃ ε > (0 : ℝ), c = ⌈a / ε⌉₊ + 1 ∧ r ≤ ((2 ^ l : ℕ) : ℝ) ^ (-1 / 2 - ε) ∧
        4 * γ₀ ^ 2 * c * d ≤ ((2 ^ l : ℕ) : ℝ) ^ (2 * ε ^ 2 / (a + ε))) ∨
      ((∀ c', thetaQ (2 ^ l) q * tZero (2 ^ l) ^ c' ≤ √q → c' ≤ c) ∧ r ≤
        (√(2 ^ l : ℕ))⁻¹ / (γ₀ * thetaQ (2 ^ l) q * tZero (2 ^ l) ^ 3 * √(a * d * log (2 ^ l : ℕ))))) :
    r ≤ (q : ℝ) ^ (-1 / (c : ℝ)) / (2 ^ η * γ₀ * √(c * d * (2 ^ l : ℕ))) := by
  have hθ := one_le_thetaQ (a := l) (q := q) (by omega)
  have hn : (1 : ℝ) ≤ (2 ^ l : ℕ) := by exact_mod_cast Nat.one_le_two_pow
  have two_rpow_le : (2 : ℝ) ^ η ≤ 2 := (rpow_le_rpow_of_exponent_le one_le_two hη1).trans_eq (rpow_one 2)
  suffices r ≤ (q : ℝ) ^ (-1 / (c : ℝ)) / (2 * γ₀ * √(c * d * (2 ^ l : ℕ))) from this.trans (by gcongr)
  rcases cases with ⟨rfl, hr⟩ | ⟨ε, hε, hcε, hr, factor⟩ | ⟨largest, hr⟩ <;> refine hr.trans ?_
  · logs
  · exact rpow_le_of_ceil hn hγ hd hq ha hε hcε hqa factor
  · have c_le := le_log_of_le hq h ha hqa
    have log_pos : 0 < a * d * log (2 ^ l : ℕ) := by
      nlinarith [show (2 : ℝ) ≤ c from mod_cast hc, show (1 : ℝ) ≤ d from mod_cast hd]
    rw [mul_assoc γ₀]
    exact div_le_of_largest hn hγ hd hq hc (by positivity) (sqrt_pos.2 log_pos)
      (rpow_inv_mul_sqrt_le hθ hq hc c_le (lt_of_not_ge fun le => (largest (c + 1) le).not_gt c.lt_succ_self))

end Rates

/-! ## The three reasons in the proof of Theorem 9.1 -/

section

variable {a q d m : ℕ}

/-- Proof of Theorem 9.1, first item: `k_* = k + 1 ≤ 3k/2`; so `k_*² L + k_*⁴ ≤ C (k² L + k⁴)` for `L = log 2n`. -/
theorem succ_rank_le {k L : ℝ} (hk : 2 ≤ k) (hL : 0 ≤ L) :
    (k + 1) ^ 2 * L + (k + 1) ^ 4 ≤ (3 / 2) ^ 4 * (k ^ 2 * L + k ^ 4) := by
  have rank : k + 1 ≤ 3 / 2 * k := by linarith
  calc _ ≤ (3 / 2 * k) ^ 2 * L + (3 / 2 * k) ^ 4 := by gcongr
    _ ≤ _ := by logs

/-- Proof of Theorem 9.1, first item: `k² log 2n + k⁴ ≤ 2 (k² log n + k⁴)` because `k² log 2 ≤ k⁴`. -/
theorem log_two_mul_le {n : ℕ} (hn : 1 ≤ n) {k : ℝ} (hk : 1 ≤ k) :
    k ^ 2 * log (2 * n) + k ^ 4 ≤ 2 * (k ^ 2 * log n + k ^ 4) := by
  have small : k ^ 2 * log 2 ≤ k ^ 4 := by logs
  logs

/-- Proof of Theorem 9.1, first item: `log m_* ≤ C (k² log 2n + k⁴) ≤ C (k² log n + k⁴)` for `k_* = k + 1`. -/
theorem log_mStar_succ_le (C : ℕ) {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) :
    log (ModuleLattices.samplingRank C n (k + 1)) ≤ 81 / 8 * C * (k ^ 2 * log n + k ^ 4) :=
  have rank : (2 : ℝ) ≤ k := mod_cast hk
  calc _ ≤ C * ((k + 1) ^ 2 * log (2 * n) + (k + 1) ^ 4) := by simpa using log_mStar_le_mul (C := C) (k := k + 1) hn
    _ ≤ C * ((3 / 2) ^ 4 * (k ^ 2 * log (2 * n) + k ^ 4)) := by gcongr; exact succ_rank_le rank (by logs)
    _ ≤ C * ((3 / 2) ^ 4 * (2 * (k ^ 2 * log n + k ^ 4))) := by
      gcongr
      exact log_two_mul_le hn (one_le_two.trans rank)
    _ = _ := by ring

/-- Proof of Theorem 9.1: its first inequality implies (Large modulus). -/
theorem largeModulus_of_prime (hq : q.Prime) {t₀ : ℝ} (ht : 0 ≤ t₀)
    (h : 2 * t₀ ^ (d + m) ≤ (q : ℝ) ^ ((d * m : ℝ) / (d + m))) : LargeModulus (2 ^ a) q d m 1 t₀ := by
  rw [LargeModulus, div_one]
  exact (mul_le_mul_of_nonneg_right (thetaQ_le_two hq) (by positivity)).trans h

/-- Proof of Theorem 9.1: parameters with `σ_s = σ_e ≥ σ` and `B₀ = B` that satisfy (Small ratio) for
`γ₀ = 21/10`, `η = 1/2`. -/
theorem exists_errParams {n : ℕ} (hn : n ≠ 0) (hk : d + m ≠ 0) (hq : q ≠ 0) {σ B : ℝ} (hσ : 0 ≤ σ) (hB : 1 ≤ B)
    (h : 3 * σ * √((d + m) * n) ≤ (q : ℝ) ^ ((m : ℝ) / (d + m))) :
    ∃ E : ErrParams, E.σs = E.σe ∧ σ ≤ E.σe ∧ E.B₀ = B ∧ SmallRate n q d m E (21 / 10) (1 / 2) := by
  have hk' : (0 : ℝ) < d + m := by exact_mod_cast Nat.pos_of_ne_zero hk
  obtain ⟨s, hs0, hσ, h⟩ : ∃ s, 0 < s ∧ σ ≤ s ∧ 3 * s * √((d + m) * n) ≤ (q : ℝ) ^ ((m : ℝ) / (d + m)) := by
    obtain rfl | h0 := hσ.eq_or_lt
    · exact ⟨q ^ ((m : ℝ) / (d + m)) / (3 * √((d + m) * n)), by positivity, by positivity, le_of_eq (by field_simp)⟩
    · exact ⟨σ, h0, le_rfl, h⟩
  have hxy : (d : ℝ) / (d + m) + m / (d + m) = 1 := by field_simp
  refine ⟨⟨s, s, B, hs0, hs0, by rw [div_self hs0.ne']; exact ⟨le_rfl, 1, by simp⟩, hB⟩, rfl, hσ, rfl,
    (smallRate_iff_mul_le hk hn hq (by norm_num)).2 (le_trans ?_ h)⟩
  rw [ErrParams.σ, ← rpow_add hs0, hxy, rpow_one, ← sqrt_eq_rpow, mul_assoc 3]
  have lt_three : √2 * (21 / 10) < 3 := by linarith [(sqrt_lt' (x := 2) (y := 10 / 7) (by norm_num)).2 (by norm_num)]
  gcongr

/-- Proof of Theorem 9.1: the probability. -/
theorem prob_bound_le {n : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (hq : 2 ≤ q) {B : ℝ} (hB : 1 ≤ B) :
    12 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-(1 / 2 / 5) * n) + exp (-(1 / 2) ^ 2 * ((d + m) * n) / B ^ 4) ≤
      13 * (3 / 2) ^ (d + m) * log (2 * q) * exp (-n / (10 * B ^ 4)) := by
  have hB4 : 1 ≤ B ^ 4 := one_le_pow₀ hB
  have hk : (2 : ℝ) ≤ d + m := by exact_mod_cast add_le_add hd hm
  have lattice : exp (-(1 / 2 / 5) * n) ≤ exp (-n / (10 * B ^ 4)) := by
    rw [exp_le_exp, le_div_iff₀ (by positivity)]
    nlinarith [n.cast_nonneg (α := ℝ)]
  have exponent : n / (10 * B ^ 4) ≤ (d + m) * n / (4 * B ^ 4) := by logs
  have solution : exp (-(1 / 2) ^ 2 * ((d + m) * n) / B ^ 4) ≤ exp (-n / (10 * B ^ 4)) := by logs
  have one_le : 1 ≤ (3 / 2 : ℝ) ^ (d + m) * log (2 * q) := by logs [1 ≤ log (2 * q)]
  rw [mul_assoc 12, mul_assoc 13]
  generalize (3 / 2 : ℝ) ^ (d + m) * log (2 * q) = x at *
  calc _ ≤ 12 * x * exp (-n / (10 * B ^ 4)) + exp (-n / (10 * B ^ 4)) := by gcongr
    _ = (12 * x + 1) * exp (-n / (10 * B ^ 4)) := by ring
    _ ≤ _ := by gcongr; linarith

end

/-! ## The growth of `θ_q` (Remark 12.11); Gaussian coefficients (Remark 12.12, first paragraph) -/

open Finset Filter MeasureTheory ProbabilityTheory

/-- The number of divisors of `q` is at most `C q^ε`. -/
theorem exists_card_divisors_le {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, ∀ q : ℕ, #q.divisors ≤ C * (q : ℝ) ^ ε := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 : ℝ) ^ ε⁻¹)
  set K := max 1 (ε * log 2)⁻¹
  have hK : 1 ≤ K := le_max_left _ _
  have hl : 0 < ε * log 2 := mul_pos hε (log_pos one_lt_two)
  refine ⟨K ^ N, fun q => ?_⟩
  rcases eq_or_ne q 0 with rfl | hq
  · simp; positivity
  have key (p : ℕ) (hp : p.Prime) (v : ℕ) : ((v + 1 : ℕ) : ℝ) ≤ (if p < N then K else 1) * ((p : ℝ) ^ v) ^ ε := by
    split_ifs with h
    · have h1 : (v : ℝ) * (ε * log 2) + 1 ≤ ((p : ℝ) ^ v) ^ ε := by logs
      have h2 : 1 ≤ K * (ε * log 2) := (inv_mul_cancel₀ hl.ne').ge.trans (by gcongr; exact le_max_right _ _)
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) v]
    · have h1 : (2 : ℝ) ≤ (p : ℝ) ^ ε := by logs [hN.trans (mod_cast not_lt.1 h : (N : ℝ) ≤ p)]
      logs [v.lt_two_pow_self]
  have hq' : ∏ p ∈ q.primeFactors, (p : ℝ) ^ q.factorization p = q := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_factorization_pow_eq_self hq)
  rw [Nat.card_divisors hq, Nat.cast_prod]
  refine (prod_le_prod₀ (fun _ _ => by positivity) fun p hp => key p (Nat.prime_of_mem_primeFactors hp) _).trans ?_
  rw [prod_mul_distrib, Real.finsetProd_rpow _ _ fun p _ => by positivity, hq', ← prod_filter, prod_const]
  gcongr
  exact (card_le_card (t := range N) fun p hp => mem_range.2 (mem_filter.1 hp).2).trans_eq (card_range N)

/-- PAPER. Remark 12.11: the number of divisors of `q` is `q^(o(1))`. -/
theorem card_divisors_le_rpow {ε : ℝ} (hε : 0 < ε) : ∀ᶠ q : ℕ in atTop, #q.divisors ≤ (q : ℝ) ^ ε := by
  obtain ⟨C, hC⟩ := exists_card_divisors_le (half_pos hε)
  asymp

/-- Every fixed power of `t₀ = 10 (log n + 2)` is eventually at most `n^ε`. -/
theorem tZero_pow_le (c : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ l in atTop, tZero (2 ^ l) ^ c ≤ ((2 ^ l : ℕ) : ℝ) ^ ε := by
  asymp [tZero]

/-- If `n^a' ≤ q`, then `q^(1/2) / θ_q ≥ n^(a'/3) ≥ t₀^c'` for all large `n = 2^l`. -/
theorem eventually_le_sqrt_div_thetaQ {a' : ℝ} (ha' : 0 < a') (c : ℕ) :
    ∀ᶠ l in atTop, ∀ q : ℕ, ((2 ^ l : ℕ) : ℝ) ^ a' ≤ q →
      ((2 ^ l : ℕ) : ℝ) ^ (a' / 3) ≤ √q / thetaQ (2 ^ l) q ∧ tZero (2 ^ l) ^ c ≤ ((2 ^ l : ℕ) : ℝ) ^ (a' / 3) := by
  obtain ⟨Q, hQ⟩ := eventually_atTop.1 (card_divisors_le_rpow (show (0 : ℝ) < 1 / 6 by norm_num))
  filter_upwards [tZero_pow_le c (show 0 < a' / 3 by positivity),
    (by asymp : ∀ᶠ l : ℕ in atTop, ((Q + 1 : ℕ) : ℝ) ≤ ((2 ^ l : ℕ) : ℝ) ^ a')] with l power large q le_q
  have q_large : Q + 1 ≤ q := by exact_mod_cast large.trans le_q
  have θ_le := (thetaQ_le_card_divisors (a := l) (by omega)).trans (hQ q (by omega))
  refine ⟨?_, power⟩
  calc _ ≤ (q : ℝ) ^ (1 / 3 : ℝ) := by logs
    _ = √q / (q : ℝ) ^ (1 / 6 : ℝ) := by
        rw [sqrt_eq_rpow, ← rpow_sub (mod_cast (by omega : 0 < q))]
        norm_num
    _ ≤ _ := by gcongr; exact one_pos.trans_le (one_le_thetaQ (by omega))

/-- PAPER. Remark 12.11, last sentence, for `n = 2^l`. -/
theorem eventually_tZero_pow_le {a a' : ℝ} (ha' : 0 < a') (_ha : a' ≤ a) (c : ℕ) :
    ∀ᶠ l in atTop, ∀ q : ℕ, ((2 ^ l : ℕ) : ℝ) ^ a' ≤ q → q ≤ ((2 ^ l : ℕ) : ℝ) ^ a →
      ((2 ^ l : ℕ) : ℝ) ^ (a' / 3) ≤ √q / thetaQ (2 ^ l) q ∧ tZero (2 ^ l) ^ c ≤ ((2 ^ l : ℕ) : ℝ) ^ (a' / 3) :=
  (eventually_le_sqrt_div_thetaQ ha' c).mono fun _ bound q le _ => bound q le

variable {ς : ℝ}

/-- Remark 12.12: `𝔼 x² ≤ ς²/(2π)` for `x ∼ D_{ℤ,ς}`. -/
theorem sqMomentLE_integerGaussian (hς : 0 < ς) :
    ModuleLattices.Moment (integerGaussian ς).toMeasure id (ς / √(2 * π)) := by
  obtain ⟨m, le, sum⟩ := hasSum_integerGaussian_sq hς
  exact ⟨(PMF.integrable_iff_summable _).2 sum.summable,
    (PMF.integral_eq_ex ..).trans_le (sum.tsum_eq.trans_le (by rwa [div_pow, sq_sqrt (by positivity)]))⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {E : ErrParams} {n d m : ℕ} [NeZero n]
  {s : Ω → Fin d → Negacyclic ℤ n} {e : Ω → Fin m → Negacyclic ℤ n}

variable (P E s e) in
/-- The coefficients are independent, with the distributions `D_{ℤ,ς}` for `ς = (2π)^(1/2) σ_s` and `(2π)^(1/2) σ_e`. -/
structure GaussCoef : Prop where
  law : ∀ p, HasLaw (fun x => coef (s x) (e x) p) (integerGaussian (√(2 * π) * E.width d m p.1)).toMeasure P
  indep : iIndepFun (fun p x => coef (s x) (e x) p) P

@[sign] private theorem width_pos (i) : 0 < E.width d m i := by cases i; exacts [E.σs_pos, E.σe_pos]

/-- Remark 12.12: these distributions satisfy the first hypothesis of Theorem C. -/
theorem GaussCoef.indepCoef (h : GaussCoef P E s e) : IndepCoef P E s e := by
  refine ⟨fun p => (h.law p).aemeasurable, h.indep, fun p => ?_⟩
  have := sqMomentLE_integerGaussian (ς := √(2 * π) * E.width d m p.1) (by positivity)
  rw [mul_div_cancel_left₀ _ (by positivity)] at this
  exact this.comp (h.law p)

/-- Remark 12.12: `p₀ ≤ k n exp(-(B₀ - 1)²/2)`. -/
theorem GaussCoef.pZero_le [IsProbabilityMeasure P] (h : GaussCoef P E s e) :
    pZero P E s e ≤ (d + m) * n * exp (-(1 / 2) * (E.B₀ - 1) ^ 2) := by
  have key (p) : P.real {x | E.B₀ * E.width d m p.1 < |(coef (s x) (e x) p : ℝ)|} ≤
      exp (-(1 / 2) * (E.B₀ - 1) ^ 2) := by
    have hς : 0 < √(2 * π) * E.width d m p.1 := by positivity
    have t := integerGaussianAt_tail hς (x := 1 / 2 * (E.B₀ - 1) ^ 2) (by positivity) 0
    rw [div_self (intMass_pos hς 0).ne', one_mul, ← neg_mul, integerGaussianAt_zero] at t
    rw [(h.law p).measureReal_eq (p := fun z : ℤ => E.B₀ * E.width d m p.1 < |(z : ℝ)|) .of_discrete, measureReal_def,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ .of_discrete]
    refine le_trans (PMF.pr_mono _ fun z hz => ?_) t
    have hB := E.one_le
    rw [Set.mem_ofPred_eq, ← mul_assoc, mul_one_div_cancel two_ne_zero, one_mul, sqrt_sq (by linarith), mul_pow,
      sq_sqrt (by positivity), mul_div_cancel_left₀ _ (by positivity), sub_zero, add_sub_cancel, ← mul_pow,
      ← sq_abs (z : ℝ), mul_comm]
    exact pow_le_pow_left₀ (by positivity) (le_of_lt hz) 2
  rw [pZero, Set.ofPred_exists]
  refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun p _ => key p).trans_eq ?_)
  simp

end QL.MLWE
