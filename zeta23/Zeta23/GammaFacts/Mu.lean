/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Mu.lean — the remaining H-Γ fields from the digamma series.  Canonical text: the paper [eq:mufacts]:
"μ is even, smooth, increasing in |τ|, μ ≥ μ(0) > −1, μ(τ) = (1/2π)log(|τ|/2π)
+ O(τ⁻²), μ′(τ) ≪ |τ|⁻¹ (|τ| ≥ 1)" plus the [eq:muints] integrals.
The ψ-toolkit is developed at a parametrized abscissa
a ∈ (0,1) (covers ζ's a = 1/4 and, composed with the recurrence, Theorem E's
a = 1/4 + κ/2).  Foundation: Zeta23.DigammaSeries.
-/
import Zeta23.Analytic.Stirling
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section

namespace Zeta23
namespace MuFields

open Complex Filter Topology

variable {a : ℝ}

/-- Points a + it with a ∈ (0,1) avoid the integers. -/
lemma abscissa_mem (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    ((a : ℂ) + Complex.I * (t : ℂ)) ∈ Complex.integerComplement := by
  rintro ⟨k, hk⟩
  have hre := congrArg Complex.re hk; simp at hre
  have h0 : (0 : ℤ) < k := by exact_mod_cast (hre ▸ ha0 : (0 : ℝ) < k)
  have h1 : k < 1 := by exact_mod_cast (hre ▸ ha1 : (k : ℝ) < 1)
  omega

/-- The real part of the n-th series term on the vertical line Re = a. -/
lemma re_term_eq (t : ℝ) (n : ℕ) :
    ((1 : ℂ) / ((n : ℂ) + 1) - 1 / (((a : ℂ) + Complex.I * t) + n + 1)).re
      = 1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2) := by
  rw [Complex.sub_re]; congr 1
  · rw [show (1 : ℂ) / ((n : ℂ) + 1) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  · rw [one_div, Complex.inv_re, Complex.normSq_apply]; simp; ring

/-- Re(1/z) on the line. -/
lemma re_inv_eq (t : ℝ) :
    ((1 : ℂ) / ((a : ℂ) + Complex.I * t)).re = a / (a ^ 2 + t ^ 2) := by
  rw [one_div, Complex.inv_re, Complex.normSq_apply]; simp; ring

/-- Summability of the real series. -/
lemma summable_re_terms (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    Summable (fun n : ℕ =>
      1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2)) :=
  ((Zeta23.DigammaSeries.summable_digamma_series (abscissa_mem ha0 ha1 t)).map
    Complex.reCLM Complex.continuous_re).congr (re_term_eq t)

/-- **The real digamma series on vertical lines** (the paper's display in [eq:mufacts]):
Re ψ(a+it) = −γ − a/(a²+t²) + Σₙ (1/(n+1) − (n+1+a)/((n+1+a)²+t²)). -/
theorem re_digamma_vertical (ha0 : 0 < a) (ha1 : a < 1) (t : ℝ) :
    (Complex.digamma ((a : ℂ) + Complex.I * t)).re
      = -Real.eulerMascheroniConstant - a / (a ^ 2 + t ^ 2)
        + ∑' n : ℕ,
          (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + t ^ 2)) := by
  have hmem := abscissa_mem ha0 ha1 t
  rw [Zeta23.DigammaSeries.digamma_series hmem, Complex.add_re, Complex.sub_re,
    Complex.neg_re, Complex.ofReal_re, re_inv_eq t]
  congr 1
  change Complex.reCLM _ = _
  rw [Complex.reCLM.map_tsum (Zeta23.DigammaSeries.summable_digamma_series hmem)]
  exact tsum_congr (re_term_eq t)

/-! ### Monotonicity on the vertical line, and the μ order facts -/

/-- Re ψ(a + it) is monotone in t on t ≥ 0. -/
theorem re_digamma_mono (ha0 : 0 < a) (ha1 : a < 1) :
    MonotoneOn (fun t : ℝ => (Complex.digamma ((a : ℂ) + Complex.I * t)).re)
      (Set.Ici (0 : ℝ)) := by
  intro t₁ h₁ t₂ h₂ h12
  simp only [re_digamma_vertical ha0 ha1]
  have hsq : t₁ ^ 2 ≤ t₂ ^ 2 := by nlinarith [Set.mem_Ici.mp h₁]
  have hmono1 : a / (a ^ 2 + t₂ ^ 2) ≤ a / (a ^ 2 + t₁ ^ 2) :=
    div_le_div_of_nonneg_left ha0.le (by positivity) (by linarith)
  have hsum := (summable_re_terms ha0 ha1 t₁).tsum_le_tsum (fun n => by
    have hna : (0 : ℝ) < (n : ℝ) + 1 + a := by positivity
    linarith [div_le_div_of_nonneg_left hna.le (by positivity : 0 < ((n : ℝ) + 1 + a) ^ 2 + t₁ ^ 2)
      (by linarith : ((n : ℝ) + 1 + a) ^ 2 + t₁ ^ 2 ≤ ((n : ℝ) + 1 + a) ^ 2 + t₂ ^ 2)])
    (summable_re_terms ha0 ha1 t₂)
  linarith

/-- Bridge to Zeta23.mu: μ(τ) in terms of the parametrized line at a = 1/4, t = τ/2. -/
lemma mu_eq (τ : ℝ) :
    Zeta23.mu τ = (1 / (2 * Real.pi))
        * (Complex.digamma ((((1 : ℝ) / 4 : ℝ) : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
      - Real.log Real.pi / (2 * Real.pi) := by
  unfold Zeta23.mu; congr 3; push_cast; ring_nf

/-- `muLine a c₀` is monotone on `[0,∞)` for `a ∈ (0,1)`. -/
theorem muLine_monotoneOn (ha0 : 0 < a) (ha1 : a < 1) (c₀ : ℝ) :
    MonotoneOn (Zeta23.muLine a c₀) (Set.Ici (0 : ℝ)) := fun t₁ h₁ t₂ h₂ h12 => by
  have hmono := re_digamma_mono ha0 ha1
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp h₁] : (0 : ℝ) ≤ t₁ / 2))
    (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp h₂] : (0 : ℝ) ≤ t₂ / 2)) (by linarith)
  unfold Zeta23.muLine
  linarith [mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]

/-- `muLine a c₀` attains its minimum at `0` for `a ∈ (0,1)`. -/
theorem muLine_zero_le (ha0 : 0 < a) (ha1 : a < 1) (c₀ τ : ℝ) :
    Zeta23.muLine a c₀ 0 ≤ Zeta23.muLine a c₀ τ := by
  rcases le_total 0 τ with h | h
  · exact muLine_monotoneOn ha0 ha1 c₀ (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h
  · rw [← Zeta23.muLine_even a c₀ τ]
    exact muLine_monotoneOn ha0 ha1 c₀ (Set.mem_Ici.mpr le_rfl)
      (Set.mem_Ici.mpr (by linarith)) (by linarith)

/-- `muLine a c₀ 0 > -1` for `a ∈ [1/4, 1)` and `c₀ ≥ -log π / (2π)`. -/
theorem neg_one_lt_muLine_zero (ha4 : 1 / 4 ≤ a) (ha1 : a < 1) {c₀ : ℝ}
    (hc₀ : -(Real.log Real.pi / (2 * Real.pi)) ≤ c₀) :
    (-1 : ℝ) < Zeta23.muLine a c₀ 0 := by
  have ha0 : 0 < a := by linarith
  unfold Zeta23.muLine
  rw [show ((0 : ℝ) / 2 : ℝ) = (0 : ℝ) by norm_num, re_digamma_vertical ha0 ha1 0]
  have hS : (0 : ℝ) ≤ ∑' n : ℕ,
      (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + (0 : ℝ) ^ 2)) :=
    tsum_nonneg fun n => by
      have hna : (0 : ℝ) < (n : ℝ) + 1 + a := by positivity
      rw [show ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + (0 : ℝ) ^ 2) = 1 / ((n : ℝ) + 1 + a)
        by field_simp; ring]
      linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (n : ℝ) + 1)
        (by linarith : (n : ℝ) + 1 ≤ (n : ℝ) + 1 + a)]
  have hinv : a / (a ^ 2 + (0 : ℝ) ^ 2) ≤ 4 := by
    rw [show a / (a ^ 2 + (0 : ℝ) ^ 2) = 1 / a by field_simp; ring, div_le_iff₀ ha0]; linarith
  have hlogπ : Real.log Real.pi < 1.4 := by
    have h1 := Real.log_lt_log Real.pi_pos Real.pi_lt_four
    have h2 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have h2π : 0 < 2 * Real.pi := by positivity
  set S := ∑' n : ℕ,
    (1 / ((n : ℝ) + 1) - ((n : ℝ) + 1 + a) / (((n : ℝ) + 1 + a) ^ 2 + (0 : ℝ) ^ 2))
  have hsum : -6.07 ≤ -Real.eulerMascheroniConstant - a / (a ^ 2 + (0 : ℝ) ^ 2) + S
      - Real.log Real.pi := by linarith [Real.eulerMascheroniConstant_lt_two_thirds]
  have h607 : -1 < (1 / (2 * Real.pi)) * (-6.07) := by
    have : (1 / (2 * Real.pi)) * 6.07 < 1 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_one h2π]; linarith [Real.pi_gt_d2]
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))
  linarith [show (1 / (2 * Real.pi)) * (-Real.eulerMascheroniConstant - a / (a ^ 2 + (0 : ℝ) ^ 2) + S
      - Real.log Real.pi) = (1 / (2 * Real.pi)) * (-Real.eulerMascheroniConstant
      - a / (a ^ 2 + (0 : ℝ) ^ 2) + S) + -(Real.log Real.pi / (2 * Real.pi)) by ring]

/-- [eq:mufacts] "increasing in |τ|": μ is monotone on τ ≥ 0. -/
theorem mu_monotoneOn : MonotoneOn Zeta23.mu (Set.Ici (0 : ℝ)) := by
  rw [Zeta23.mu_eq_muLine]; exact muLine_monotoneOn (by norm_num) (by norm_num) _

/-- [eq:mufacts] "μ ≥ μ(0)". -/
theorem mu_zero_le (τ : ℝ) : Zeta23.mu 0 ≤ Zeta23.mu τ := by
  rw [Zeta23.mu_eq_muLine]; exact muLine_zero_le (by norm_num) (by norm_num) _ τ

/-- [eq:mufacts] "μ(0) > −1". -/
theorem neg_one_lt_mu_zero : (-1 : ℝ) < Zeta23.mu 0 := by
  rw [Zeta23.mu_eq_muLine]; exact neg_one_lt_muLine_zero le_rfl (by norm_num) le_rfl

/-! ### The derivative bound μ′ ≪ 1/|τ|  (via the trigamma series) -/

/-- Summability of the quarter-line trigamma comparison series. -/
lemma summable_quarter_line (t : ℝ) :
    Summable (fun n : ℕ => (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹) := by
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) ?_ ?_
  · simpa only [Real.rpow_two] using Real.summable_nat_rpow_inv.mpr (one_lt_two : (1 : ℝ) < 2)
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    gcongr; nlinarith

/-- Trigamma tail bound on the quarter line: Σ'ₙ ((1/4+n)² + t²)⁻¹ ≤ 12/|t| for |t| ≥ 1/2. -/
lemma trigamma_tail_le {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    ∑' n : ℕ, (((1 / 4 : ℝ) + n) ^ 2 + t ^ 2)⁻¹ ≤ 12 / |t| := by
  have ht0 : (0 : ℝ) < |t| := by linarith
  have htsq : (0 : ℝ) < t ^ 2 := by nlinarith [sq_abs t]
  set N : ℕ := ⌈|t|⌉₊ + 2 with hN
  have h2N : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hNle : (N : ℝ) ≤ |t| + 3 := by
    rw [hN]; push_cast; linarith [Nat.ceil_lt_add_one (abs_nonneg t)]
  rw [← (summable_quarter_line t).sum_add_tsum_nat_add N]
  have hhead : ∑ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹ ≤ 10 / |t| := by
    calc ∑ i ∈ Finset.range N, (((1 / 4 : ℝ) + i) ^ 2 + t ^ 2)⁻¹
        ≤ ∑ _i ∈ Finset.range N, (t ^ 2)⁻¹ :=
          Finset.sum_le_sum fun i _ => inv_anti₀ htsq (by nlinarith)
      _ = (N : ℝ) * (|t| ^ 2)⁻¹ := by simp [sq_abs]
      _ ≤ (7 * |t|) * (|t| ^ 2)⁻¹ := by gcongr; linarith
      _ ≤ 10 / |t| := by rw [show 7 * |t| * (|t| ^ 2)⁻¹ = 7 / |t| by field_simp]; gcongr; norm_num
  have htail : ∑' i : ℕ, (((1 / 4 : ℝ) + ((i + N : ℕ) : ℝ)) ^ 2 + t ^ 2)⁻¹ ≤ 1 / |t| := by
    rw [one_div |t|]
    refine (Real.tsum_le_of_sum_range_le (c := ((N : ℝ) - 1)⁻¹) (fun _ => by positivity) fun K => ?_).trans
      (inv_anti₀ ht0 (show |t| ≤ (N : ℝ) - 1 by rw [hN]; push_cast; linarith [Nat.le_ceil |t|]))
    have htel := Finset.sum_range_sub' (f := fun i : ℕ => ((i : ℝ) + N - 1)⁻¹) K
    simp only [Nat.cast_zero, zero_add] at htel
    calc ∑ i ∈ Finset.range K, (((1 / 4 : ℝ) + ((i + N : ℕ) : ℝ)) ^ 2 + t ^ 2)⁻¹
        ≤ ∑ i ∈ Finset.range K, (((i : ℝ) + N - 1)⁻¹ - (((i + 1 : ℕ) : ℝ) + N - 1)⁻¹) :=
          Finset.sum_le_sum fun i _ => by
            have hp1 : (0 : ℝ) < (i : ℝ) + N - 1 := by linarith [Nat.cast_nonneg (α := ℝ) i]
            have hp2 : (0 : ℝ) < (i : ℝ) + N := by linarith
            rw [show (((i + 1 : ℕ) : ℝ) + N - 1) = (i : ℝ) + N by push_cast; ring,
              inv_sub_inv hp1.ne' hp2.ne', show (i : ℝ) + N - ((i : ℝ) + N - 1) = 1 by ring,
              ← inv_eq_one_div (((i : ℝ) + N - 1) * ((i : ℝ) + N))]
            exact inv_anti₀ (mul_pos hp1 hp2) (by push_cast; nlinarith [hp2, sq_nonneg t])
      _ = ((N : ℝ) - 1)⁻¹ - ((K : ℝ) + N - 1)⁻¹ := htel
      _ ≤ ((N : ℝ) - 1)⁻¹ := by
          linarith [inv_nonneg.mpr (by linarith [Nat.cast_nonneg (α := ℝ) K] : (0 : ℝ) ≤ (K : ℝ) + N - 1)]
  linarith [show 10 / |t| + 1 / |t| ≤ 12 / |t| by rw [← add_div]; gcongr; norm_num]

set_option backward.isDefEq.respectTransparency false in
/-- Derivative bound `|deriv (muLine a c₀) τ| ≤ (24 / π) / |τ|` for `a ∈ [1/4, 1)` and `|τ| ≥ 1`. -/
theorem muLine_deriv_bound_const (ha4 : 1 / 4 ≤ a) (ha1 : a < 1) (c₀ τ : ℝ) (hτ : 1 ≤ |τ|) :
    |deriv (Zeta23.muLine a c₀) τ| ≤ (24 / Real.pi) / |τ| := by
  have ha0 : 0 < a := by linarith
  have hτ0 : (0 : ℝ) < |τ| := by linarith
  set zA : ℂ := (a : ℂ) + (Complex.I / 2) * (τ : ℂ) with hzA
  have hzA_eq : zA = (a : ℂ) + Complex.I * ((τ / 2 : ℝ) : ℂ) := by rw [hzA]; push_cast; ring
  have hmem : zA ∈ Complex.integerComplement := hzA_eq.symm ▸ abscissa_mem ha0 ha1 (τ / 2)
  have hginner : HasDerivAt (fun x : ℝ => (a : ℂ) + (Complex.I / 2) * (x : ℂ)) (Complex.I / 2) τ := by
    simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (Complex.I / 2)).const_add (a : ℂ)
  have hre : HasDerivAt (fun x : ℝ => (Complex.digamma ((a : ℂ) + (Complex.I / 2) * (x : ℂ))).re)
      (((Complex.I / 2) • deriv Complex.digamma zA).re) τ :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ
      (show HasDerivAt (fun x : ℝ => Complex.digamma ((a : ℂ) + (Complex.I / 2) * (x : ℂ)))
          ((Complex.I / 2) • deriv Complex.digamma zA) τ from
        HasDerivAt.scomp τ (Zeta23.Stirling.differentiableAt_digamma hmem).hasDerivAt hginner)
  have hmuD : HasDerivAt (Zeta23.muLine a c₀)
      (1 / (2 * Real.pi) * (((Complex.I / 2) • deriv Complex.digamma zA).re)) τ := by
    have h5 : Zeta23.muLine a c₀ = fun x : ℝ =>
        1 / (2 * Real.pi) * (Complex.digamma ((a : ℂ) + (Complex.I / 2) * (x : ℂ))).re + c₀ :=
      funext fun x => by
        unfold Zeta23.muLine
        rw [show (a : ℂ) + Complex.I * ((x / 2 : ℝ) : ℂ) = (a : ℂ) + (Complex.I / 2) * (x : ℂ) by
          push_cast; ring]
    rw [h5]; exact (hre.const_mul (1 / (2 * Real.pi))).add_const c₀
  rw [hmuD.deriv]
  have hnorm_term : ∀ n : ℕ, ‖(1 : ℂ) / (zA + n) ^ 2‖ = ((a + n) ^ 2 + (τ / 2) ^ 2)⁻¹ := fun n => by
    rw [norm_div, norm_one, norm_pow, one_div, Complex.sq_norm, Complex.normSq_apply, hzA_eq]
    simp; ring
  have hcmp : ∀ n : ℕ, ((a + n) ^ 2 + (τ / 2) ^ 2)⁻¹ ≤ (((1 / 4 : ℝ) + n) ^ 2 + (τ / 2) ^ 2)⁻¹ :=
    fun n => inv_anti₀ (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have hsummable_a : Summable (fun n : ℕ => ((a + n) ^ 2 + (τ / 2) ^ 2)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) hcmp (summable_quarter_line (τ / 2))
  have hψ'bound : ‖deriv Complex.digamma zA‖ ≤ 24 / |τ| := by
    rw [(Zeta23.Stirling.hasSum_trigamma hmem).tsum_eq.symm]
    calc ‖∑' n : ℕ, (1 : ℂ) / (zA + n) ^ 2‖ ≤ ∑' n : ℕ, ‖(1 : ℂ) / (zA + n) ^ 2‖ :=
          norm_tsum_le_tsum_norm (hsummable_a.congr fun n => (hnorm_term n).symm)
      _ = ∑' n : ℕ, ((a + n) ^ 2 + (τ / 2) ^ 2)⁻¹ := tsum_congr hnorm_term
      _ ≤ ∑' n : ℕ, (((1 / 4 : ℝ) + n) ^ 2 + (τ / 2) ^ 2)⁻¹ :=
          hsummable_a.tsum_le_tsum hcmp (summable_quarter_line (τ / 2))
      _ ≤ 12 / |τ / 2| := trigamma_tail_le (by rw [abs_div, abs_two]; linarith)
      _ = 24 / |τ| := by rw [abs_div, abs_two]; field_simp; norm_num
  have hval : |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
      ≤ ‖deriv Complex.digamma zA‖ / 2 :=
    (Complex.abs_re_le_norm _).trans_eq (by
      rw [norm_smul, norm_div, Complex.norm_I, show ‖(2 : ℂ)‖ = 2 from by norm_num]; ring)
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi))]
  have hπ : (0 : ℝ) < Real.pi := Real.pi_pos
  calc 1 / (2 * Real.pi) * |(((Complex.I / 2) • deriv Complex.digamma zA).re)|
      ≤ 1 / (2 * Real.pi) * ((24 / |τ|) / 2) := by gcongr; exact hval.trans (by gcongr)
    _ ≤ (24 / Real.pi) / |τ| := by
        rw [show 1 / (2 * Real.pi) * ((24 / |τ|) / 2) = (6 / Real.pi) / |τ| by field_simp; ring]
        gcongr; norm_num

/-- [eq:mufacts] "μ′(τ) ≪ |τ|⁻¹" (the GammaFacts.deriv_bound field shape). -/
theorem mu_deriv_bound : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| → |deriv Zeta23.mu τ| ≤ C / |τ| := by
  refine ⟨24 / Real.pi, fun τ hτ => ?_⟩
  rw [Zeta23.mu_eq_muLine]
  exact muLine_deriv_bound_const le_rfl (by norm_num) _ τ hτ

end MuFields
end Zeta23
