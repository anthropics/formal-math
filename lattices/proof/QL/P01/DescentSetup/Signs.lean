/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Pmf.Uniform
import Mathlib.Algebra.Order.Chebyshev
import QL.Gauss.Continuous.Polynomial
import QL.LinAlg.Positive.Complex
import QL.Num.Logs.Basic
public import QLStatement.P01.Three.Descent
import QL.Gauss.Continuous.Stein
public import PaperDefs.Common.Probability

/-! # Sums with random signs (proof of Lemma 22.18, Steps 2 and 3)

Signs are uniform on `κ → Bool`, and a bound `E X ≤ M` is written `∑ s, X s ≤ card * M`. -/

public section

namespace QL.Descent

open Finset Real ProbabilityTheory PMF
open scoped Nat

/-- The sign that a bit stands for. -/
@[expose] def sgn (b : Bool) : ℝ := if b then 1 else -1

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The sum of the numbers `c l` with the signs `s l`. -/
@[expose] noncomputable def signed (c : κ → ℂ) (s : κ → Bool) : ℂ := ∑ l, (sgn (s l) : ℂ) * c l

section Averages

variable {Ω : Type} [Fintype Ω]

/-- Markov's inequality for `exp X`. -/
private theorem pr_gt_le [Nonempty Ω] {X : Ω → ℝ} {M : ℝ} (h : ∑ s, exp (X s) ≤ Fintype.card Ω * M) (x : ℝ) :
    (uniformOfFintype Ω).prob {s | x < X s} ≤ M * exp (-x) := by
  refine (pr_mono _ fun s hs => exp_le_exp.2 (le_of_lt hs)).trans
    ((pr_le_ex_div (fun _ _ => (exp_pos _).le) (exp_pos x)).trans ?_)
  rw [ex_uniform_eq_div, exp_neg, ← div_eq_mul_inv]
  gcongr
  exact (div_le_iff₀' (by positivity)).2 h

private theorem hasSum_sum_exp (X : Ω → ℝ) : HasSum (fun k : ℕ => (∑ s, X s ^ k) / k !) (∑ s, exp (X s)) := by
  simp_rw [sum_div]
  exact hasSum_sum fun s _ => exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (X s)

/-- The triangle inequality for the norm `(E|X|^k)^(1/k)` (Step 2). -/
private theorem sum_add_pow_le {f g : Ω → ℝ} (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s) {M A B : ℝ} (hM : 0 ≤ M)
    (hA : 0 ≤ A) (hB : 0 ≤ B) {k : ℕ} (hk : k ≠ 0) (h : ∑ s, f s ^ k ≤ M * A ^ k) (h' : ∑ s, g s ^ k ≤ M * B ^ k) :
    ∑ s, (f s + g s) ^ k ≤ M * (A + B) ^ k := by
  have root {x C : ℝ} (hx : 0 ≤ x) (hC : 0 ≤ C) :
      x ≤ M * C ^ k ↔ x ^ (k : ℝ)⁻¹ ≤ M ^ (k : ℝ)⁻¹ * C := by
    rw [← rpow_le_rpow_iff (z := (k : ℝ)⁻¹) hx (by positivity) (by positivity), mul_rpow hM (by positivity),
      pow_rpow_inv_natCast hC hk]
  have := Lp_add_le_of_nonneg univ (p := k) (by exact_mod_cast Nat.pos_of_ne_zero hk) (fun s _ => hf s) fun s _ => hg s
  simp only [rpow_natCast, one_div] at this
  rw [root (sum_nonneg fun s _ => pow_nonneg (hf s) _) hA] at h
  rw [root (sum_nonneg fun s _ => pow_nonneg (hg s) _) hB] at h'
  rw [root (sum_nonneg fun s _ => pow_nonneg (add_nonneg (hf s) (hg s)) _) (add_nonneg hA hB)]
  linarith

/-- The last display of Step 2, first inequality, for moments `E|X|^k ≤ k! a^k` (`a = 2b`). -/
private theorem sum_exp_mul_le_tsum {X : Ω → ℝ} {a μ : ℝ} (ha : 0 ≤ a) (hμ : 0 ≤ μ) (hr : a * μ < 1)
    (h : ∀ k : ℕ, 1 ≤ k → ∑ s, |X s| ^ k ≤ Fintype.card Ω * (k ! * a ^ k)) :
    ∑ s, exp (μ * X s) ≤ Fintype.card Ω * (1 + ∑' k : ℕ, (a * μ) ^ (k + 2)) + μ * ∑ s, X s := by
  have geometric := ((summable_nat_add_iff 2).2 (summable_geometric_of_lt_one (by positivity) hr)).hasSum.mul_left
    (Fintype.card Ω : ℝ)
  have tail := hasSum_le (fun k => ?_) ((hasSum_nat_add_iff' 2).2 (hasSum_sum_exp fun s => μ * X s)) geometric
  · simp [sum_range_succ, ← mul_sum] at tail
    linarith
  · simp_rw [mul_pow, ← mul_sum]
    rw [div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((sum_le_sum fun s _ => (le_abs_self _).trans (abs_pow _ _).le).trans
      (h _ (by omega))) (by positivity)).trans_eq ?_
    ring

end Averages

private theorem sgn_mul_self (b : Bool) : (sgn b : ℂ) * sgn b = 1 := by cases b <;> simp [sgn]

/-- The sign at `l` is changed. -/
private def flip (l : κ) (s : κ → Bool) : κ → Bool := Function.update s l (!s l)

private theorem sgn_flip {κ : Type} [DecidableEq κ] (l : κ) (s : κ → Bool) : sgn (flip l s l) = -sgn (s l) := by
  cases h : s l <;> simp [flip, sgn, h]

private theorem two_mul_sum {M : Type} [Semiring M] (l : κ) (G : (κ → Bool) → M) :
    2 * ∑ s, G s = ∑ s, (G s + G (flip l s)) := by
  have : Function.Involutive (flip l) := fun s => by simp [flip]
  rw [sum_add_distrib, this.bijective.sum_comp G, two_mul]

private theorem signed_sub_flip (c : κ → ℂ) (l : κ) (s : κ → Bool) :
    signed c s - signed c (flip l s) = 2 * (sgn (s l) * c l) := by
  rw [signed, signed, ← sum_sub_distrib, sum_eq_single l (fun j _ hj => by simp [flip, hj]) (by simp), sgn_flip]
  push_cast; ring

private theorem sum_signed_mul (c c' : κ → ℂ) :
    ∑ s, signed c s * signed c' s = Fintype.card (κ → Bool) * ∑ l, c l * c' l := by
  simp only [signed.eq_1 c, sum_mul]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun l _ => mul_left_cancel₀ two_ne_zero ?_
  rw [two_mul_sum l, sum_congr rfl (g := fun _ => 2 * (c l * c' l)), sum_const, card_univ, nsmul_eq_mul]
  · ring
  · intro s _
    rw [sgn_flip]
    push_cast
    linear_combination sgn (s l) * c l * signed_sub_flip c' l s + 2 * c l * c' l * sgn_mul_self (s l)

private theorem mul_pow_sub_le {u v w : ℝ} (h : u - v = 2 * w) (k : ℕ) :
    w * u ^ (2 * k + 1) + -w * v ^ (2 * k + 1) ≤
      (2 * k + 1) * w ^ 2 * u ^ (2 * k) + (2 * k + 1) * w ^ 2 * v ^ (2 * k) := by
  have pair (i j : ℕ) (e : i + j = 2 * k) : u ^ i * v ^ j + u ^ j * v ^ i ≤ u ^ (2 * k) + v ^ (2 * k) := by
    have same_sign : 0 ≤ (|u| ^ i - |v| ^ i) * (|u| ^ j - |v| ^ j) := by
      obtain le | le := le_total |u| |v|
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (by gcongr)) (sub_nonpos.2 (by gcongr))
      · exact mul_nonneg (sub_nonneg.2 (by gcongr)) (sub_nonneg.2 (by gcongr))
    have le_abs (i j : ℕ) : u ^ i * v ^ j ≤ |u| ^ i * |v| ^ j := (le_abs_self _).trans_eq (by simp [abs_mul])
    rw [← (even_two_mul k).pow_abs u, ← (even_two_mul k).pow_abs v, ← e, pow_add, pow_add]
    linarith [le_abs i j, le_abs j i]
  have sum := sum_le_card_nsmul (range (2 * k + 1)) _ _ fun i hi => pair i (2 * k - i) (by grind)
  have flip := sum_flip (n := 2 * k) fun i => u ^ (2 * k - i) * v ^ i
  have geometric := geom_sum₂_mul u v (2 * k + 1)
  rw [sum_congr rfl fun i hi => by rw [Nat.sub_sub_self (mem_range_succ_iff.1 hi)]] at flip
  simp only [sum_add_distrib, ← flip, card_range, nsmul_eq_mul, h, add_tsub_cancel_right] at sum geometric
  push_cast at sum
  linear_combination w ^ 2 * sum - w * geometric

/-- The even moments of a centered Gaussian of variance `d²` are `(2k-1)!! d^(2k)` (Step 2). -/
private theorem integral_pow_gaussianReal (v : NNReal) (k : ℕ) :
    ∫ x, x ^ (2 * k) ∂gaussianReal 0 v = (2 * k - 1)‼ * (v : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one 2, integral_pow_add_two_gaussianReal, ih, show 2 * k + 2 - 1 = 2 * k + 1 from rfl,
      Nat.doubleFactorial_add_one]
    push_cast
    ring

/-- Step 2, second sentence: the even moments of a sum `∑ s_l c_l` with real `c_l` are at most those of a centered
Gaussian random variable of the same variance `d² = ∑ c_l²`. -/
private theorem sum_pow_le_gaussianReal (c : κ → ℝ) {v : NNReal} (hv : (v : ℝ) = ∑ l, c l ^ 2) (k : ℕ) :
    ∑ s : κ → Bool, (∑ l, sgn (s l) * c l) ^ (2 * k) ≤
      Fintype.card (κ → Bool) * ∫ x, x ^ (2 * k) ∂gaussianReal 0 v := by
  set Y : (κ → Bool) → ℝ := fun s => ∑ l, sgn (s l) * c l with hY
  have step (k : ℕ) : ∑ s, Y s ^ (2 * k + 2) ≤ (2 * k + 1) * v * ∑ s, Y s ^ (2 * k) := by
    have h (s) : Y s ^ (2 * k + 2) = ∑ l, sgn (s l) * c l * Y s ^ (2 * k + 1) := by rw [← sum_mul, pow_succ']
    simp_rw [h]
    rw [sum_comm, hv, mul_sum _ _ (_ + _), sum_mul]
    refine sum_le_sum fun l _ => le_of_mul_le_mul_left ?_ two_pos
    rw [mul_sum _ _ (_ * _), two_mul_sum l, two_mul_sum l]
    refine sum_le_sum fun s _ => ?_
    have e : Y s - Y (flip l s) = 2 * (sgn (s l) * c l) := by
      simpa [signed] using congrArg Complex.re (signed_sub_flip (fun l => c l) l s)
    have e' : (sgn (s l) * c l) ^ 2 = c l ^ 2 := by cases s l <;> simp [sgn]
    simpa [sgn_flip, e'] using mul_pow_sub_le e k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [mul_add_one 2, integral_pow_add_two_gaussianReal]
    refine (step k).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans_eq ?_)
    push_cast
    ring

private theorem doubleFactorial_le (k : ℕ) : (2 * k - 1)‼ ≤ k ! * 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 from rfl, Nat.doubleFactorial_add_one, Nat.factorial_succ, pow_succ]
    nlinarith [Nat.zero_le (k ! * 2 ^ k)]

/-- Step 2: the moment of order `2k` of a real sum is at most `(2k-1)!! d^(2k) ≤ k! (2d²)^k`. -/
private theorem sum_sq_pow_le (c : κ → ℝ) (k : ℕ) :
    ∑ s : κ → Bool, ((∑ l, sgn (s l) * c l) ^ 2) ^ k ≤
      Fintype.card (κ → Bool) * k ! * (2 * ∑ l, c l ^ 2) ^ k := by
  have h := sum_pow_le_gaussianReal c (v := .mk (∑ l, c l ^ 2) (by positivity)) rfl k
  rw [integral_pow_gaussianReal, NNReal.coe_mk] at h
  simp_rw [← pow_mul]
  refine h.trans ?_
  rw [mul_pow, mul_assoc, ← mul_assoc (k ! : ℝ)]
  gcongr
  exact_mod_cast doubleFactorial_le k

/-- Step 2, first display, first inequality: `E|Y|^(2k) ≤ k! (2b)^k`, by the triangle inequality for the squares of the
real and the imaginary part of `Y`, whose variances add up to at most `b`. -/
private theorem sum_norm_pow_le {c : κ → ℂ} {b : ℝ} (hc : ∑ l, ‖c l‖ ^ 2 ≤ b) {k : ℕ} (hk : 1 ≤ k) :
    ∑ s, (‖signed c s‖ ^ 2) ^ k ≤ Fintype.card (κ → Bool) * (k ! * (2 * b) ^ k) := by
  have var : ∑ l, (c l).re ^ 2 + ∑ l, (c l).im ^ 2 ≤ b := by
    simpa only [← sum_add_distrib, Complex.sq_norm, Complex.normSq_apply, ← sq] using hc
  have e (s) : ‖signed c s‖ ^ 2 = (∑ l, sgn (s l) * (c l).re) ^ 2 + (∑ l, sgn (s l) * (c l).im) ^ 2 := by
    simp [Complex.sq_norm, Complex.normSq_apply, ← sq, signed]
  simp_rw [e]
  refine (sum_add_pow_le (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) (by positivity) (by positivity) (by positivity)
    (by omega) (sum_sq_pow_le _ k) (sum_sq_pow_le _ k)).trans ?_
  rw [mul_assoc, ← mul_add]
  gcongr

/-- Step 2, first display, second inequality: `E|Y Y'|^k ≤ k! (2b)^k`, by the Cauchy-Schwarz inequality. -/
private theorem sum_norm_mul_pow_le {c c' : κ → ℂ} {b : ℝ} (hc : ∑ l, ‖c l‖ ^ 2 ≤ b) (hc' : ∑ l, ‖c' l‖ ^ 2 ≤ b)
    {k : ℕ} (hk : 1 ≤ k) :
    ∑ s, ‖signed c s * signed c' s‖ ^ k ≤ Fintype.card (κ → Bool) * (k ! * (2 * b) ^ k) := by
  have hb : 0 ≤ b := le_trans (by positivity) hc
  simp_rw [norm_mul, mul_pow ‖_‖]
  refine (abs_le_of_sq_le_sq' ((sum_mul_sq_le_sq_mul_sq ..).trans ?_) (by positivity)).2
  simp_rw [pow_right_comm ‖_‖ k 2]
  rw [sq (_ * _)]
  exact mul_le_mul (sum_norm_pow_le hc hk) (sum_norm_pow_le hc' hk) (by positivity) (by positivity)

/-- Step 2: `E exp(|Y|²/(4b)) ≤ 2`, the sum of the series `∑ 2^(-k)`. -/
private theorem sum_exp_norm_sq_le {c : κ → ℂ} {b : ℝ} (hb : 0 < b) (hc : ∑ l, ‖c l‖ ^ 2 ≤ b) :
    ∑ s, exp (‖signed c s‖ ^ 2 / (4 * b)) ≤ Fintype.card (κ → Bool) * 2 := by
  refine hasSum_le (fun k => ?_) (hasSum_sum_exp _) (hasSum_geometric_two.mul_left _)
  obtain rfl | hk := k.eq_zero_or_pos
  · simp
  simp_rw [div_pow _ (4 * b)]
  rw [← sum_div, div_div, div_le_iff₀ (by positivity)]
  refine (sum_norm_pow_le hc hk).trans_eq ?_
  rw [show 2 * b = 1 / 2 * (4 * b) by ring, mul_pow]
  ring

/-- Step 2, last display, for the real or the imaginary part `X = re (ζ Y Y')` of `± Y Y'`: `E exp(μ X) ≤ exp(μ E X + 8
b² μ²)`. Here `E(Y Y') = ∑ c_l c'_l`. -/
private theorem sum_exp_re_le {c c' : κ → ℂ} {b μ : ℝ} (hb : 0 < b) (hc : ∑ l, ‖c l‖ ^ 2 ≤ b)
    (hc' : ∑ l, ‖c' l‖ ^ 2 ≤ b) (hμ : 0 ≤ μ) (hμb : μ ≤ 1 / (4 * b)) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ∑ s, exp (μ * (ζ * (signed c s * signed c' s)).re) ≤
      Fintype.card (κ → Bool) * exp (μ * (ζ * ∑ l, c l * c' l).re + 8 * b ^ 2 * μ ^ 2) := by
  have hr : 2 * b * μ ≤ 1 / 2 := (mul_le_mul_of_nonneg_left hμb (by positivity)).trans_eq (by field)
  have h := sum_exp_mul_le_tsum (X := fun s => (ζ * (signed c s * signed c' s)).re) (by positivity) hμ
    (hr.trans_lt one_half_lt_one) fun k hk => le_trans (sum_le_sum fun s _ => pow_le_pow_left₀ (abs_nonneg _)
      ((Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, hζ, one_mul])) k) (sum_norm_mul_pow_le hc hc' hk)
  have geom : ∑' k : ℕ, (2 * b * μ) ^ (k + 2) ≤ 8 * b ^ 2 * μ ^ 2 := by
    simp_rw [pow_add]
    rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) (by linarith)]
    calc (1 - 2 * b * μ)⁻¹ * (2 * b * μ) ^ 2 ≤ (1 / 2)⁻¹ * (2 * b * μ) ^ 2 := by gcongr; linarith
      _ = _ := by ring
  rw [← Complex.re_sum, ← mul_sum, sum_signed_mul, mul_left_comm ζ, ← Complex.ofReal_natCast,
    Complex.re_ofReal_mul] at h
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (Nat.cast_nonneg _)))
  nlinarith [mul_le_mul_of_nonneg_left geom (Nat.cast_nonneg (α := ℝ) (Fintype.card (κ → Bool)))]

/-- The tail of `|Y|²` for a sum `Y` with random signs: Markov's inequality for `exp(|Y|²/(4b))`. -/
theorem pr_signed_gt {c : κ → ℂ} {b : ℝ} (hb : 0 < b) (hc : ∑ l, ‖c l‖ ^ 2 ≤ b) (x : ℝ) :
    (uniformOfFintype (κ → Bool)).prob {s | x < ‖signed c s‖ ^ 2} ≤ 2 * exp (-x / (4 * b)) := by
  have := pr_gt_le (sum_exp_norm_sq_le hb hc) (x / (4 * b))
  simpa [div_lt_div_iff_of_pos_right (by positivity : 0 < 4 * b), neg_div] using this

/-- One of the four events of Step 3: Markov's inequality for the product over `i` of the `exp(μ X)`, `μ = ε/(16 b)`. -/
private theorem pr_re_gt {c c' : κ → ℂ} {b ε : ℝ} (hb : 0 < b) (hc : ∑ l, ‖c l‖ ^ 2 ≤ b)
    (hc' : ∑ l, ‖c' l‖ ^ 2 ≤ b) (hε : 0 < ε) (hε4 : ε ≤ 4) {n : ℕ} (hn : 0 < n) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (uniformOfFintype (Fin n → κ → Bool)).prob
      {s | ε * b < (ζ * ((n : ℂ)⁻¹ * ∑ i, signed c (s i) * signed c' (s i) - ∑ l, c l * c' l)).re} ≤
      exp (-(ε ^ 2 * n) / 32) := by
  set μ := ε / (16 * b) with hμ
  set m := (ζ * ∑ l, c l * c' l).re with hm
  let X : (κ → Bool) → ℝ := fun s => (ζ * (signed c s * signed c' s)).re
  have factor : ∑ s, exp (μ * X s) ≤ Fintype.card (κ → Bool) * exp (μ * m + ε ^ 2 / 32) := by
    convert sum_exp_re_le hb hc hc' (μ := μ) (by positivity) (by logs) hζ using 4
    logs
  have product : ∑ s : Fin n → κ → Bool, exp (∑ i, μ * X (s i)) ≤
      Fintype.card (Fin n → κ → Bool) * exp (n * (μ * m + ε ^ 2 / 32)) := by
    simp_rw [exp_sum]
    rw [← Fintype.sum_pow fun s => exp (μ * X s), Fintype.card_fun, Fintype.card_fin, exp_nat_mul, Nat.cast_pow,
      ← mul_pow]
    gcongr
  convert pr_gt_le product (n * μ * (ε * b + m)) using 1
  · congr 2 with s
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [← mul_sum, ← Complex.re_sum, ← mul_sum, mul_sub, Complex.sub_re, ← hm, mul_left_comm ζ,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul, lt_sub_iff_add_lt,
      lt_inv_mul_iff₀ hn', mul_comm (n : ℝ) μ, mul_assoc μ, mul_lt_mul_iff_right₀ (by positivity)]
  · rw [← exp_add, hμ]
    congr 1
    field

/-- The mean of `n` independent products `Y Y'` is within `√2 ε b` of its expectation, except with probability
at most `4 exp(-ε² n/32)`. -/
theorem pr_mean_signed_gt {c c' : κ → ℂ} {b ε : ℝ} (hb : 0 < b) (hc : ∑ l, ‖c l‖ ^ 2 ≤ b)
    (hc' : ∑ l, ‖c' l‖ ^ 2 ≤ b) (hε : 0 < ε) (hε4 : ε ≤ 4) {n : ℕ} (hn : 0 < n) :
    (uniformOfFintype (Fin n → κ → Bool)).prob
      {s | √2 * ε * b < ‖(n : ℂ)⁻¹ * ∑ i, signed c (s i) * signed c' (s i) - ∑ l, c l * c' l‖} ≤
      4 * exp (-(ε ^ 2 * n) / 32) := by
  have key {z : ℂ} (hz : √2 * ε * b < ‖z‖) : ∃ ζ ∈ ({1, -1, Complex.I, -Complex.I} : Finset ℂ),
      ε * b < (ζ * z).re := by
    by_contra! h
    have re_le : |z.re| ≤ ε * b := abs_le.2 ⟨by simpa [neg_le] using h (-1), by simpa using h 1⟩
    have im_le : |z.im| ≤ ε * b := abs_le.2 ⟨by simpa [neg_le] using h Complex.I, by simpa using h (-Complex.I)⟩
    exact absurd ((Complex.norm_le_sqrt_two_mul_max z).trans (by rw [mul_assoc]; gcongr; exact max_le re_le im_le))
      hz.not_ge
  refine (pr_mono _ fun s => key).trans ((pr_exists_le _ _ fun ζ hζ => pr_re_gt hb hc hc' hε hε4 hn ?_).trans ?_)
  · simp only [mem_insert, mem_singleton] at hζ
    rcases hζ with rfl | rfl | rfl | rfl <;> simp
  · gcongr
    exact_mod_cast card_le_four

/-! ## Functionals with random signs, at all places at once (Step 3) -/

open scoped MatrixOrder

variable {V ι : Type} [Fintype V] [Fintype ι]

/-- The sum of the functionals `u l` with the signs `s l`. -/
@[expose] def signedFun (u : κ → ι → ℝ) (s : κ → Bool) : ι → ℝ := ∑ l, sgn (s l) • u l

theorem complexValue_signedFun {κ : Type} [Fintype κ] (u : κ → ι → ℝ) (s : κ → Bool) (z : ι → ℂ) :
    complexValue (signedFun u s) z = signed (fun l => complexValue (u l) z) s := by
  simp [signedFun, signed]

/-- Step 2: the variances of the real and the imaginary part of `f̂(z)` add up to `B(z, z̄)`, for `B = ∑ u_l²`. -/
private theorem sum_normSq_complexValue {κ : Type} [Fintype κ] (u : κ → ι → ℝ) (z : ι → ℂ) :
    ∑ l, ‖complexValue (u l) z‖ ^ 2 = hermitianProduct (∑ l, sqf (u l)) z := by simp

theorem sum_normSq_complexValue_le {κ : Type} [Fintype κ] {u : κ → ι → ℝ} {T : Matrix ι ι ℝ} {b : ℝ}
    (h : ∑ l, sqf (u l) ≤ b • T) (z : ι → ℂ) : ∑ l, ‖complexValue (u l) z‖ ^ 2 ≤ b * hermitianProduct T z :=
  (sum_normSq_complexValue u z).trans_le ((hermitianProduct_mono h z).trans_eq (hermitianProduct_smul ..))

omit [DecidableEq κ] in
/-- `|f̂(z)|² ≤ R B(z, z̄) ≤ R b T(z, z̄)` for all signs, where `R` is the number of terms (Step 1). -/
theorem normSq_signedFun_le {u : κ → ι → ℝ} {T : Matrix ι ι ℝ} {b : ℝ} (h : ∑ l, sqf (u l) ≤ b • T) (z : ι → ℂ)
    (s : κ → Bool) : ‖complexValue (signedFun u s) z‖ ^ 2 ≤ Fintype.card κ * (b * hermitianProduct T z) := by
  have norm_eq (l : κ) : ‖(sgn (s l) : ℂ) * complexValue (u l) z‖ = ‖complexValue (u l) z‖ := by
    rw [norm_mul, sgn]
    split <;> simp
  rw [complexValue_signedFun, signed]
  calc _ ≤ (∑ l, ‖complexValue (u l) z‖) ^ 2 := by
        gcongr
        exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun l _ => norm_eq l)
    _ ≤ Fintype.card κ * hermitianProduct (∑ l, sqf (u l)) z := sum_normSq_complexValue u z ▸ sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by gcongr; exact (hermitianProduct_mono h z).trans_eq (hermitianProduct_smul ..)

/-- The two inequalities of Step 3 hold at all places, except with small probability. -/
theorem pr_signedFun_bad {u : V → κ → ι → ℝ} {T : V → Matrix ι ι ℝ} {b ε : ℝ} (hb : 0 < b)
    (h : ∀ v, ∑ l, sqf (u v l) ≤ b • T v) (hε : 0 < ε) (hε4 : ε ≤ 4) {n m : ℕ} (hn : 0 < n)
    {Z : V → Finset (ι → ℂ)} {Z₂ : V → Finset ((ι → ℂ) × (ι → ℂ))} (hZ : ∀ v, #(Z v) ≤ m) (hZ₂ : ∀ v, #(Z₂ v) ≤ m)
    (uZ : ∀ v, ∀ z ∈ Z v, hermitianProduct (T v) z = 1)
    (uZ₂ : ∀ v, ∀ z ∈ Z₂ v, hermitianProduct (T v) z.1 = 1 ∧ hermitianProduct (T v) z.2 = 1) (x : ℝ) :
    (uniformOfFintype (Fin n → κ → Bool)).prob
      {s | ¬((∀ v i, ∀ z ∈ Z v, ‖complexValue (signedFun (u v) (s i)) z‖ ^ 2 ≤ x) ∧
        ∀ v, ∀ z ∈ Z₂ v, ‖complexBilin ((n : ℝ)⁻¹ • ∑ i, sqf (signedFun (u v) (s i)) - ∑ l, sqf (u v l)) z.1 z.2‖ ≤
          √2 * ε * b)} ≤
      2 * Fintype.card V * m * n * exp (-x / (4 * b)) + 4 * Fintype.card V * m * exp (-(ε ^ 2 * n) / 32) := by
  set μ := uniformOfFintype (Fin n → κ → Bool)
  have unit {v z} (hz : hermitianProduct (T v) z = 1) : ∑ l, ‖complexValue (u v l) z‖ ^ 2 ≤ b := by
    simpa [hz] using sum_normSq_complexValue_le (h v) z
  have values : μ.prob {s | ∃ v ∈ univ, ∃ i ∈ univ, ∃ z ∈ Z v, x < ‖complexValue (signedFun (u v) (s i)) z‖ ^ 2} ≤
      #(univ : Finset V) * (#(univ : Finset (Fin n)) * (m * (2 * exp (-x / (4 * b))))) := by
    refine μ.pr_exists_le _ fun v _ => μ.pr_exists_le _ fun i _ => (μ.pr_exists_le _ fun z hz => ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hZ v) (by positivity))
    simp only [complexValue_signedFun, μ]
    rw [← pi_uniform]
    exact (pr_pi_eval (fun _ => uniformOfFintype (κ → Bool)) i
      {s | x < ‖signed (fun l => complexValue (u v l) z) s‖ ^ 2}).trans_le (pr_signed_gt hb (unit (uZ v z hz)) x)
  have means : μ.prob {s | ∃ v ∈ univ, ∃ z ∈ Z₂ v, √2 * ε * b <
      ‖complexBilin ((n : ℝ)⁻¹ • ∑ i, sqf (signedFun (u v) (s i)) - ∑ l, sqf (u v l)) z.1 z.2‖} ≤
        #(univ : Finset V) * (m * (4 * exp (-(ε ^ 2 * n) / 32))) := by
    refine μ.pr_exists_le _ fun v _ => (μ.pr_exists_le _ fun z hz => ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hZ₂ v) (by positivity))
    simpa [complexValue_signedFun] using
      pr_mean_signed_gt hb (unit (uZ₂ v z hz).1) (unit (uZ₂ v z hz).2) hε hε4 hn
  refine le_trans ((μ.pr_mono fun s hs => ?_).trans (μ.pr_union_le _ _))
    ((add_le_add values means).trans_eq (by simp; ring))
  simpa [imp_iff_not_or, -not_and, not_and_or] using hs

end QL.Descent
