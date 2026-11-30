/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Int.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import QL.Num.Series.Basic
import QL.Num.Logs.Basic
public import QL.Num.Special.Numbers

/-! # Bounds for the Gaussian mass of a coset of `ℤ` -/

public section

namespace QL

open Real Set

variable {s a ε x t : ℝ}

/-! ## The dual mass as a series (P01, (A.1)) -/

/-- `∑_k e^(-π g(k)) ≤ e^(-π a) / (1 - e^(-π b))` if `g(k) ≥ a + b k`. -/
theorem tsum_exp_le_geometric {g : ℕ → ℝ} {b : ℝ} (hb : 0 < b) (h : ∀ k, a + b * k ≤ g k) :
    ∑' k, exp (-π * g k) ≤ exp (-π * a) * (1 - exp (-π * b))⁻¹ := by
  have ratio_lt : exp (-π * b) < 1 := exp_lt_one_iff.2 (by nlinarith [pi_pos])
  refine (Real.tsum_le_geometric (fun _ => (exp_pos _).le) (exp_pos _).le ratio_lt fun k => ?_).2
  rw [← exp_nat_mul, ← exp_add]
  exact exp_le_exp.2 (by nlinarith [pi_pos, h k])

/-- `∑_{n ≥ 1} q^(n²) ≤ q / (1 - q³)` for `q = e^(-π b)`, since `n² ≥ 1 + 3 (n - 1)`. -/
theorem tsum_exp_sq_le {b : ℝ} (hb : 0 < b) : ∑' n : ℕ, exp (-π * (((n : ℝ) + 1) ^ 2 * b)) ≤
    exp (-π * b) * (1 - exp (-π * b) ^ 3)⁻¹ := by
  rw [← exp_nat_mul, Nat.cast_ofNat, mul_left_comm 3]
  refine tsum_exp_le_geometric (by positivity) fun n => ?_
  have le_sq : (n : ℝ) ≤ n ^ 2 := mod_cast Nat.le_self_pow two_ne_zero n
  linarith [mul_le_mul_of_nonneg_left le_sq hb.le]

theorem exp_neg_pi_mul_sq_le (ha : 1 ≤ a) : exp (-π * a ^ 2) ≤ 1 / 13 :=
  (exp_neg_pi_mul_le (one_le_pow₀ ha)).trans (by norm_num)

/-- The terms of `l` and `-l` are equal. -/
theorem intMass_inv_sub_one (ha : 0 < a) :
    intMass a⁻¹ 0 - 1 = 2 * ∑' n : ℕ, exp (-π * (((n : ℝ) + 1) ^ 2 * a ^ 2)) := by
  simp only [intMass_zero_eq (inv_pos.2 ha), inv_pow, div_inv_eq_mul, add_sub_cancel_left]

/-- `ρ_{1/a}(ℤ ∖ 0) = 2 ∑_{n ≥ 1} q^(n²)` for `q = e^(-π a²)`. -/
theorem hasSum_exp_pow_sq (ha : 0 < a) :
    HasSum (fun n : ℕ => exp (-π * a ^ 2) ^ (n + 1) ^ 2) ((intMass a⁻¹ 0 - 1) / 2) := by
  have term (n : ℕ) : exp (-π * ((n + 1) ^ 2 * a ^ 2)) = exp (-π * a ^ 2) ^ (n + 1) ^ 2 := by
    rw [← exp_nat_mul]
    push_cast
    ring_nf
  have summable : Summable fun n : ℕ => exp (-π * ((n + 1) ^ 2 * a ^ 2)) := by
    simpa [Function.comp_def] using (gaussSummable_int (inv_pos.2 ha) 0).comp_injective
      (i := fun n : ℕ => (n : ℤ) + 1) fun _ _ e => by simpa using e
  rw [intMass_inv_sub_one ha, mul_div_cancel_left₀ _ two_ne_zero]
  simpa only [term] using summable.hasSum

private theorem intMass_sub_one (hs : 0 < s) : intMass s 0 - 1 = ∑' z : {z : ℤ // z ≠ 0}, gaussianWeight s (z : ℝ) := by
  simpa [intMass, gaussianSum, gaussianWeight] using gaussianSum_sub_one (gaussSummable_int hs 0) (o := 0) (by simp)

/-- PAPER. P01 (A.1), for every real `a ≥ 1`; `n + 1` is the printed `l`. -/
theorem rho_int_le (ha : 1 ≤ a) :
    ∑' z : {z : ℤ // z ≠ 0}, gaussianWeight (1 / a) (z : ℝ) = 2 * ∑' n : ℕ, Real.exp (-π * a ^ 2 * (n + 1) ^ 2) ∧
    2 * ∑' n : ℕ, Real.exp (-π * a ^ 2 * (n + 1) ^ 2) ≤ 2 * Real.exp (-π * a ^ 2) / (1 - Real.exp (-3 * π)) ∧
    2 * Real.exp (-π * a ^ 2) / (1 - Real.exp (-3 * π)) ≤ 2.01 * Real.exp (-π * a ^ 2) := by
  have pos := one_pos.trans_le ha
  have ratio_le : Real.exp (-π * a ^ 2) ^ 3 ≤ Real.exp (-3 * π) := by logs
  have small : Real.exp (-3 * π) ≤ (1 / 13) ^ 3 := by interval
  simp only [mul_assoc (-π), mul_comm (a ^ 2)]
  refine ⟨by rw [one_div, ← intMass_sub_one (inv_pos.2 pos), intMass_inv_sub_one pos], ?_, ?_⟩
  · rw [mul_div_assoc, div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ((tsum_exp_sq_le (by positivity)).trans ?_) two_pos.le
    gcongr
    linarith
  · rw [div_le_iff₀ (by linarith)]
    nlinarith [Real.exp_pos (-π * a ^ 2)]

/-- The two ends of (A.1). -/
theorem intMass_inv_sub_one_le (ha : 1 ≤ a) : intMass a⁻¹ 0 - 1 ≤ 2.01 * exp (-π * a ^ 2) := by
  obtain ⟨series, geometric, numeric⟩ := rho_int_le ha
  rw [intMass_sub_one (inv_pos.2 (one_pos.trans_le ha)), ← one_div]
  exact series.trans_le (geometric.trans numeric)

/-- `ρ_(1/s)(ℤ ∖ 0) ≥ 2 e^(-π s²)` (P02, proof of Fact 2.3 (d)(iii)). -/
theorem two_mul_exp_le_intMass (hs : 0 < s) : 2 * exp (-π * s ^ 2) ≤ intMass s⁻¹ 0 - 1 := by
  have := (gaussSummable_int (inv_pos.2 hs) 0).sum_le_tsum {0, 1, -1} fun _ _ => (exp_pos _).le
  rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at this
  norm_num [intMass, gaussianSum] at this ⊢
  linarith

/-- `ρ_(1/s)(ℤ ∖ 0) ≤ 2 x / (1 - x³)` for `e^(-π s²) ≤ x < 1`. -/
theorem intMass_inv_le_div (hs : 0 < s) (hx : exp (-π * s ^ 2) ≤ x) (h1 : x < 1) :
    intMass s⁻¹ 0 - 1 ≤ 2 * x / (1 - x ^ 3) := by
  have h0 := (exp_pos _).trans_le hx
  have cube_lt : 0 < 1 - x ^ 3 := sub_pos.2 (pow_lt_one₀ h0.le h1 three_ne_zero)
  have := tsum_exp_sq_le (b := s ^ 2) (by positivity)
  rw [intMass_inv_sub_one hs, mul_div_assoc, div_eq_mul_inv x]
  exact mul_le_mul_of_nonneg_left (this.trans (mul_le_mul hx (by gcongr) (by bound) h0.le)) two_pos.le

theorem intMass_inv_le_inv (hs : 0 < s) (hx : 2 * exp (-π * s ^ 2) ≤ x) (h1 : x < 1) : intMass s⁻¹ 0 ≤ (1 - x)⁻¹ := by
  have h0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have cube_le : (x / 2) ^ 3 ≤ x := by nlinarith [mul_pos h0 h0]
  have := intMass_inv_le_div (x := x / 2) hs (by linarith) (by linarith)
  calc _ ≤ 1 + 2 * (x / 2) / (1 - (x / 2) ^ 3) := by linarith
    _ ≤ 1 + 2 * (x / 2) / (1 - x) := by gcongr
    _ = _ := by field_simp [(sub_pos.2 h1).ne']; ring

/-- `ρ_(1/t)(ℤ)^n ≤ 1 + ε` for `t ≥ √(log (2n (1 + 1/ε)) / π)` [MR07, proof of Lemma 3.3]. -/
theorem intMass_inv_pow_le {n : ℕ} (hε : 0 < ε) (hn : 1 ≤ n) (ht : √(log (2 * n * (1 + 1 / ε)) / π) ≤ t) :
    0 < t ∧ intMass t⁻¹ 0 ^ n ≤ 1 + ε := by
  have hx : 2 < 2 * n * (1 + 1 / ε) := by logs
  have t0 : 0 < t := lt_of_lt_of_le (by logs) ht
  have hq : 2 * exp (-π * t ^ 2) ≤ ε / (1 + ε) / n := by
    rw [sqrt_le_left t0.le, show 1 + 1 / ε = (1 + ε) / ε by field_simp; ring] at ht
    logs
  have hq1 : ε / (1 + ε) / n < 1 := by logs
  have bernoulli := one_add_mul_le_pow (a := -(ε / (1 + ε) / n)) (by linarith) n
  refine ⟨t0, (pow_le_pow_left₀ (intMass_pos (inv_pos.2 t0) 0).le (intMass_inv_le_inv t0 hq hq1) n).trans ?_⟩
  rw [inv_pow]
  exact inv_le_of_inv_le₀ (by positivity) (le_of_eq_of_le (by field_simp; ring) bernoulli)

/-- `ρ_(1/s)(ℤ ∖ 0) ≤ 2.001 e^(-π s²)` for `s ≥ 1` (P02, proof of Fact 2.3 (d)(iii)). -/
theorem intMass_inv_le (hs : 1 ≤ s) : intMass s⁻¹ 0 - 1 ≤ 2.001 * exp (-π * s ^ 2) := by
  have hq := exp_neg_pi_mul_sq_le hs
  have h0 := exp_pos (-π * s ^ 2)
  have cube_le := pow_le_pow_left₀ h0.le hq 3
  refine (intMass_inv_le_div (by linarith) le_rfl (by linarith)).trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith

/-! ## The mass of a coset -/

/-- (Poisson) for `ℤ` and (A.1): `ρ_s(ℤ - c)` lies between `(1 - θ) s` and `(1 + θ) s`. -/
theorem intMass_mem (ha : 1 ≤ a) (hs : a ≤ s) (c : ℝ) :
    (1 - 2.01 * exp (-π * a ^ 2)) * s ≤ intMass s c ∧ intMass s c ≤ (1 + 2.01 * exp (-π * a ^ 2)) * s := by
  refine intMass_mem_Icc (by linarith) ((intMass_inv_sub_one_le (ha.trans hs)).trans ?_) c
  rw [neg_mul, neg_mul]
  gcongr

/-- PAPER. P04 (A.2). -/
theorem Common.eq_poisson {s : ℝ} (hs : 1 ≤ s) (c : ℝ) :
    ∃ ϑ : ℝ, |ϑ| ≤ 3 * exp (-π * s ^ 2) ∧ ∑' v : ℤ, exp (-π * (v - c) ^ 2 / s ^ 2) = (1 + ϑ) * s := by
  simpa only [mul_div_assoc] using! (poissonSum_int (one_pos.trans_le hs)).exists_eq
    ((intMass_inv_sub_one_le hs).trans (by gcongr; norm_num)) c

/-- (A.2) with a bound `ζ` for the error. -/
theorem intMass_mem_of_le {s ζ : ℝ} (hs : 1 ≤ s) (hζ : 3 * exp (-π * s ^ 2) ≤ ζ) (c : ℝ) :
    (1 - ζ) * s ≤ intMass s c ∧ intMass s c ≤ (1 + ζ) * s := by
  obtain ⟨ϑ, small, mass_eq⟩ := Common.eq_poisson hs c
  simp only [intMass, gaussianSum, ← mul_div_assoc, mass_eq]
  constructor <;> gcongr <;> linarith [abs_le.1 small]

/-- `ρ_s(ℤ - c) ≤ 1 + s`, by comparison with the integral. -/
theorem intMass_le_one_add (hs : 0 < s) (c : ℝ) : intMass s c ≤ 1 + s := by
  have hb : 0 < π / s ^ 2 := by positivity
  have series_le := AntitoneOn.tsum_add_one_le_integral (f := fun x => exp (-(π / s ^ 2) * x ^ 2))
    (fun x (hx : 0 ≤ x) y _ h => by simp only [neg_mul]; gcongr) (integrable_exp_neg_mul_sq hb).integrableOn
    fun _ _ => (exp_pos _).le
  calc intMass s c ≤ intMass s 0 := intMass_le_zero hs c
    _ = 1 + 2 * ∑' n : ℕ, exp (-(π / s ^ 2) * ((n + 1 : ℕ) : ℝ) ^ 2) := by
        rw [intMass_zero_eq hs]
        congr with n
        push_cast
        ring_nf
    _ ≤ 1 + 2 * ∫ x in Ioi 0, exp (-(π / s ^ 2) * x ^ 2) := by gcongr
    _ = 1 + s := by
        rw [integral_gaussian_Ioi, div_div_cancel₀ pi_ne_zero, sqrt_sq hs.le]
        ring

end QL
