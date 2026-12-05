/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/GammaSide.lean — the Γ-factor side of the folded contour is
EXACTLY the paper's ∫μ:  (1/π)·Im ∫_L Γℝ'/Γℝ ds = ∫_{T₁}^{T₂} μ(t) dt  for 0 < T₁,
because Γℝ'/Γℝ is holomorphic on Re s > 0 (Cauchy–Goursat on [½,2]×[T₁,T₂] moves L to the critical-line
segment) and Re Γℝ'/Γℝ(½+it) = ½ Re ψ(¼+it/2) − ½ log π = π·μ(t)  (Γℝ(s) = π^{−s/2}Γ(s/2), μ = Zeta23.mu).
-/
import Zeta23.RvM.Defs
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Real.Pi.Bounds

open Complex MeasureTheory Set
open scoped Interval

noncomputable section

namespace Zeta23.RvM

/-- the open right half-plane -/
def rightHalfPlane : Set ℂ := {s : ℂ | 0 < s.re}

lemma isOpen_rightHalfPlane : IsOpen rightHalfPlane :=
  isOpen_lt continuous_const Complex.continuous_re

lemma Gamma_half_differentiableAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gamma (s / 2) := by
  apply Complex.differentiableAt_Gamma
  intro m h
  have := congrArg Complex.re h
  simp at this
  have : (0:ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma Gammaℝ_differentiableOn : DifferentiableOn ℂ Complex.Gammaℝ rightHalfPlane := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  have h1 : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s := by
    apply DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s :=
    (Gamma_half_differentiableAt hs).comp s (by fun_prop)
  have : Complex.Gammaℝ = fun s => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
    funext s; rw [Complex.Gammaℝ_def]
  rw [this]
  exact h1.mul h2

lemma Gammaℝ_analyticOnNhd : AnalyticOnNhd ℂ Complex.Gammaℝ rightHalfPlane :=
  Gammaℝ_differentiableOn.analyticOnNhd isOpen_rightHalfPlane

/-- logDeriv Γℝ is holomorphic on Re s > 0. -/
lemma logDeriv_Gammaℝ_differentiableOn : DifferentiableOn ℂ (logDeriv Complex.Gammaℝ) rightHalfPlane := by
  have hA := Gammaℝ_analyticOnNhd
  have hd : DifferentiableOn ℂ (deriv Complex.Gammaℝ) rightHalfPlane := hA.deriv.differentiableOn
  have : logDeriv Complex.Gammaℝ = fun s => deriv Complex.Gammaℝ s / Complex.Gammaℝ s := by
    funext s; rfl
  rw [this]
  exact hd.div hA.differentiableOn fun s hs => Complex.Gammaℝ_ne_zero_of_re_pos hs

/-- logDeriv Γℝ(s) = −(log π)/2 + ½ ψ(s/2) on Re s > 0 (ψ = Complex.digamma = Γ'/Γ). -/
theorem logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℝ s = -(Real.log Real.pi : ℂ) / 2 + (1/2 : ℂ) * Complex.digamma (s / 2) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : Complex.Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) := by
    funext s; rw [Complex.Gammaℝ_def]
  have hf : (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s ≠ 0 := by
    simp only [ne_eq, cpow_eq_zero_iff, hπ, false_and, not_false_eq_true]
  have hg : (fun s : ℂ => Complex.Gamma (s / 2)) s ≠ 0 := by
    apply Complex.Gamma_ne_zero
    intro m h
    have := congrArg Complex.re h
    simp at this
    have : (0:ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have hdf : DifferentiableAt ℂ (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hπ)
  have hdg : DifferentiableAt ℂ (fun s : ℂ => Complex.Gamma (s / 2)) s :=
    (Gamma_half_differentiableAt hs).comp s (by fun_prop)
  rw [e, logDeriv_mul (f := fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) (g := fun s : ℂ => Complex.Gamma (s / 2)) s hf hg hdf hdg]
  -- first factor
  have h1 : logDeriv (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) s = -(Real.log Real.pi : ℂ) / 2 := by
    have hder : HasDerivAt (fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2))
        ((Real.pi : ℂ) ^ (-s / 2) * Complex.log Real.pi * (-1 / 2)) s := by
      have : HasDerivAt (fun s : ℂ => -s / 2) (-1 / 2 : ℂ) s := by
        simpa using ((hasDerivAt_id s).neg.div_const (2:ℂ))
      exact this.const_cpow (Or.inl hπ)
    rw [logDeriv_apply, hder.deriv]
    have hne : (Real.pi : ℂ) ^ (-s / 2) ≠ 0 := hf
    rw [Complex.ofReal_log Real.pi_pos.le]
    field_simp
  -- second factor
  have h2 : logDeriv (fun s : ℂ => Complex.Gamma (s / 2)) s = (1/2 : ℂ) * Complex.digamma (s / 2) := by
    have := logDeriv_comp (f := Complex.Gamma) (g := fun s : ℂ => s / 2) (x := s)
      (Gamma_half_differentiableAt hs) (by fun_prop)
    rw [show (Complex.Gamma ∘ fun s : ℂ => s / 2) = fun s => Complex.Gamma (s / 2) from rfl] at this
    rw [this, Complex.digamma_def]
    have : deriv (fun s : ℂ => s / 2) s = 1 / 2 := by
      rw [deriv_div_const, deriv_id'']
    rw [this]; ring
  rw [h1, h2]

/-- on the critical line: Re(logDeriv Γℝ(½+it)) = π·μ(t). -/
theorem re_logDeriv_Gammaℝ_half (t : ℝ) :
    (logDeriv Complex.Gammaℝ (1/2 + t * I)).re = Real.pi * mu t := by
  rw [logDeriv_Gammaℝ (by simp)]
  have : ((1:ℂ)/2 + t * I) / 2 = 1 / 4 + Complex.I * t / 2 := by ring
  rw [this, mu]
  simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.mul_re,
    Complex.one_re]
  have hπ := Real.pi_ne_zero
  field_simp
  simp
  ring

/-- Generic Cauchy–Goursat contour move from the right half-contour to the critical line
`Re s = 1/2`: for any `F` holomorphic on `Re s > 0`,
`(1/π) · Im (halfContour F T₁ T₂) = (1/π) · ∫_{T₁}^{T₂} Re (F (1/2 + it)) dt`. -/
theorem halfContour_im_eq_integral_re_half {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F rightHalfPlane) (T₁ T₂ : ℝ) :
    (1 / Real.pi) * (halfContour F T₁ T₂).im =
      (1 / Real.pi) * ∫ y : ℝ in T₁..T₂, (F (1 / 2 + y * I)).re := by
  have hrect : (Set.uIcc (1/2:ℝ) 2 ×ℂ Set.uIcc T₁ T₂) ⊆ rightHalfPlane := by
    rintro s ⟨hre, -⟩
    rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hre
    show 0 < s.re; linarith [hre.1]
  have hCG := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (1/2 + T₁ * I) (2 + T₂ * I)
    (hF.mono (by simpa using hrect))
  simp only [add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, one_im, mul_im, zero_add, div_ofNat_re, div_ofNat_im, zero_div,
    re_ofNat, im_ofNat] at hCG
  have hhc : halfContour F T₁ T₂ = I * ∫ y : ℝ in T₁..T₂, F (1/2 + y * I) := by
    unfold halfContour
    have hthis := hCG
    simp only [smul_eq_mul] at hthis
    have hc : ((1/2 : ℝ) : ℂ) = (1/2 : ℂ) := by norm_num
    simp only [hc] at hthis
    linear_combination hthis
  rw [hhc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
  have hcont : Continuous fun y : ℝ => F (1/2 + y * I) := by
    refine hF.continuousOn.comp_continuous (by fun_prop : Continuous fun y : ℝ => ((1:ℂ)/2 + y * I))
      (fun y => by show 0 < ((1:ℂ)/2 + y * I).re; simp)
  rw [show ((∫ y : ℝ in T₁..T₂, F (1/2 + y * I)).re) = ∫ y : ℝ in T₁..T₂, (F (1/2 + y * I)).re from
    (Complex.reCLM.intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)).symm]

/-- (M4) the Γ-side identity: for 0 < T₁ and any T₂,
(1/π)·Im(halfContour (logDeriv Γℝ) T₁ T₂) = ∫_{T₁}^{T₂} μ. -/
theorem gamma_side {T₁ T₂ : ℝ} (_h0 : 0 < T₁) (_h0' : 0 < T₂) :
    (1 / Real.pi) * (halfContour (logDeriv Complex.Gammaℝ) T₁ T₂).im = ∫ t in T₁..T₂, mu t := by
  rw [halfContour_im_eq_integral_re_half logDeriv_Gammaℝ_differentiableOn]
  simp_rw [re_logDeriv_Gammaℝ_half]
  rw [intervalIntegral.integral_const_mul]
  field_simp

/-! ### helpers for the assembly -/

/-- μ is continuous (given H-Γ's smoothness field). -/
theorem mu_continuous (hΓ : Zeta23.GammaFacts) : Continuous mu :=
  hΓ.smooth.continuous

/-- Generic Stirling-to-log bound: if `|μ(τ) - (1/2π) log(scale·|τ|/2π)| ≤ C / τ²` for `|τ| ≥ 1`
(with `1 ≤ scale`, `0 ≤ C`), then `|μ(τ)| ≤ (C + 2) · log(scale·(τ + 3))` for `τ ≥ 1`. -/
theorem mu_le_log_of_stirling {μ : ℝ → ℝ} {scale C : ℝ} (hscale : 1 ≤ scale) (hC : 0 ≤ C)
    (hst : ∀ τ : ℝ, 1 ≤ |τ| →
      |μ τ - (1 / (2 * Real.pi)) * Real.log (scale * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2) :
    ∀ τ : ℝ, 1 ≤ τ → |μ τ| ≤ (C + 2) * Real.log (scale * (τ + 3)) := by
  intro τ hτ
  have hτ0 : (0 : ℝ) < τ := by linarith
  have h1 := hst τ (by rw [abs_of_pos hτ0]; exact hτ)
  rw [abs_of_pos hτ0] at h1
  obtain ⟨hl, hr⟩ := abs_le.mp h1
  set L : ℝ := Real.log (scale * (τ + 3)) with hLdef
  have hqt4 : (4 : ℝ) ≤ scale * (τ + 3) := by nlinarith
  have hL1 : 1 ≤ L := by
    rw [hLdef, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have harg : Real.log (scale * τ / (2 * Real.pi)) ≤ L := by
    rw [hLdef]
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
  have hCτ : |C / τ ^ 2| ≤ C := by
    rw [abs_div, abs_of_nonneg hC, abs_of_pos (by positivity : (0 : ℝ) < τ ^ 2)]
    exact div_le_self hC (by nlinarith)
  obtain ⟨hCl, hCr⟩ := abs_le.mp hCτ
  have h2π0 : 0 < 1 / (2 * Real.pi) := by positivity
  have h2π1 : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  have hlow : -(2 * L) ≤ 1 / (2 * Real.pi) * Real.log (scale * τ / (2 * Real.pi)) := by
    have h7 : Real.log (scale * τ / (2 * Real.pi)) ≥ -Real.log (2 * Real.pi) := by
      rw [Real.log_div (by positivity) (by positivity)]
      have : 0 ≤ Real.log (scale * τ) := Real.log_nonneg (by nlinarith)
      linarith
    have h8 : Real.log (2 * Real.pi) ≤ 2 * L := by
      have h9 : Real.log (2 * Real.pi) ≤ Real.log 16 :=
        Real.log_le_log (by positivity) (by nlinarith [Real.pi_lt_d2])
      have h10 : Real.log 16 = 2 * Real.log 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
      have h11 : Real.log 4 ≤ L := by rw [hLdef]; exact Real.log_le_log (by norm_num) hqt4
      linarith
    have hln2π0 : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
    have h12 := mul_le_mul_of_nonneg_left h7 h2π0.le
    have h13 : -(2 * L) ≤ 1 / (2 * Real.pi) * -(Real.log (2 * Real.pi)) := by
      have h14 := mul_le_mul h2π1 h8 hln2π0 (by norm_num)
      nlinarith
    linarith
  rw [abs_le]
  constructor
  · nlinarith
  · have hup : 1 / (2 * Real.pi) * Real.log (scale * τ / (2 * Real.pi)) ≤ L := by
      rcases le_or_gt 0 (Real.log (scale * τ / (2 * Real.pi))) with h | h
      · exact (mul_le_mul_of_nonneg_right h2π1 h).trans (by rw [one_mul]; exact harg)
      · nlinarith
    nlinarith

/-- |μ(τ)| ≪ log(τ+3) for τ ≥ 1, from H-Γ's Stirling field. -/
theorem mu_le_log (hΓ : Zeta23.GammaFacts) : ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 1 ≤ τ →
    |mu τ| ≤ C * Real.log (τ + 3) := by
  obtain ⟨C₀, hC₀⟩ := hΓ.stirling
  refine ⟨|C₀| + 2, by positivity, fun τ hτ => ?_⟩
  simpa [one_mul] using mu_le_log_of_stirling (μ := mu) (scale := 1) (C := |C₀|) le_rfl (abs_nonneg _)
    (fun t ht => by
      simpa [one_mul] using (hC₀ t ht).trans (by gcongr; exact le_abs_self _)) τ hτ

end Zeta23.RvM
