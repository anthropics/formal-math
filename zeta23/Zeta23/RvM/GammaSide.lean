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

lemma Gamma_half_differentiableAt {s : ℂ} (hs : 0 < s.re) : DifferentiableAt ℂ Complex.Gamma (s / 2) :=
  Complex.differentiableAt_Gamma (s / 2) fun m h => by
    have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m]

lemma Gammaℝ_differentiableOn : DifferentiableOn ℂ Complex.Gammaℝ rightHalfPlane := by
  rw [show Complex.Gammaℝ = fun s => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) from
    funext Complex.Gammaℝ_def]
  exact fun s hs => ((DifferentiableAt.const_cpow (by fun_prop)
    (Or.inl (by exact_mod_cast Real.pi_ne_zero))).mul
    ((Gamma_half_differentiableAt hs).comp s (by fun_prop))).differentiableWithinAt

lemma Gammaℝ_analyticOnNhd : AnalyticOnNhd ℂ Complex.Gammaℝ rightHalfPlane :=
  Gammaℝ_differentiableOn.analyticOnNhd isOpen_rightHalfPlane

/-- logDeriv Γℝ is holomorphic on Re s > 0. -/
lemma logDeriv_Gammaℝ_differentiableOn : DifferentiableOn ℂ (logDeriv Complex.Gammaℝ) rightHalfPlane :=
  Gammaℝ_analyticOnNhd.deriv.differentiableOn.div Gammaℝ_analyticOnNhd.differentiableOn
    fun _ hs => Complex.Gammaℝ_ne_zero_of_re_pos hs

lemma logDeriv_const_cpow_mul {x : ℝ} (hx : 0 < x) (c s : ℂ) :
    logDeriv (fun z : ℂ => (x : ℂ) ^ (c * z)) s = c * (Real.log x : ℂ) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hder : HasDerivAt (fun z : ℂ => (x : ℂ) ^ (c * z)) ((x : ℂ) ^ (c * s) * Complex.log x * c) s := by
    simpa using ((hasDerivAt_id s).const_mul c).const_cpow (Or.inl hx0)
  rw [logDeriv_apply, hder.deriv, ← Complex.ofReal_log hx.le, mul_assoc,
    mul_div_cancel_left₀ _ (by simp [Complex.cpow_eq_zero_iff, hx0]), mul_comm]

/-- logDeriv Γℝ(s) = −(log π)/2 + ½ ψ(s/2) on Re s > 0 (ψ = Complex.digamma = Γ'/Γ). -/
theorem logDeriv_Gammaℝ {s : ℂ} (hs : 0 < s.re) :
    logDeriv Complex.Gammaℝ s = -(Real.log Real.pi : ℂ) / 2 + (1/2 : ℂ) * Complex.digamma (s / 2) := by
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [show Complex.Gammaℝ = fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2) * Complex.Gamma (s / 2) from
      funext Complex.Gammaℝ_def,
    logDeriv_mul (f := fun s : ℂ => (Real.pi : ℂ) ^ (-s / 2)) (g := fun s : ℂ => Complex.Gamma (s / 2)) s
      (by simp [cpow_eq_zero_iff, hπ])
      (Complex.Gamma_ne_zero fun m h => by have := congrArg Complex.re h; simp at this; linarith [Nat.cast_nonneg (α := ℝ) m])
      (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hπ))
      ((Gamma_half_differentiableAt hs).comp s (by fun_prop)),
    show (fun z : ℂ => (Real.pi : ℂ) ^ (-z / 2)) = fun z => (Real.pi : ℂ) ^ ((-1 / 2 : ℂ) * z) from
      funext fun z => by congr 1; ring,
    logDeriv_const_cpow_mul Real.pi_pos,
    show (fun s : ℂ => Complex.Gamma (s / 2)) = Complex.Gamma ∘ fun s : ℂ => s / 2 from rfl,
    logDeriv_comp (g := fun s : ℂ => s / 2) (x := s) (Gamma_half_differentiableAt hs) (by fun_prop),
    Complex.digamma_def, deriv_div_const, deriv_id'']
  ring

lemma Gammaℝ_shift_differentiableAt {κ : ℝ} (hκ : 0 ≤ κ) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => Complex.Gammaℝ (z + κ)) s := by
  have hre : 0 < (s + (κ : ℂ)).re := by simp; linarith
  exact ((Gammaℝ_differentiableOn _ hre).differentiableAt
    (isOpen_rightHalfPlane.mem_nhds hre)).comp s (differentiableAt_id.add_const (κ : ℂ))

lemma arch_differentiableOn {q κ : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ) :
    DifferentiableOn ℂ (fun s : ℂ => (q : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + κ)) rightHalfPlane :=
  fun _ hs => ((DifferentiableAt.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hq.ne'))).mul
    (Gammaℝ_shift_differentiableAt hκ hs)).differentiableWithinAt

lemma arch_ne_zero {q κ : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ) {s : ℂ} (hs : 0 < s.re) :
    (q : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + κ) ≠ 0 :=
  mul_ne_zero (by simp [Complex.cpow_eq_zero_iff, (by exact_mod_cast hq.ne' : (q : ℂ) ≠ 0)])
    (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))

lemma logDeriv_arch_differentiableOn {q κ : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ) :
    DifferentiableOn ℂ (logDeriv fun s : ℂ => (q : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + κ))
      rightHalfPlane :=
  have hA := (arch_differentiableOn hq hκ).analyticOnNhd isOpen_rightHalfPlane
  hA.deriv.differentiableOn.div hA.differentiableOn fun _ hs => arch_ne_zero hq hκ hs

/-- General archimedean log-derivative: `logDeriv (q^{s/2} · Γℝ(s + κ)) = (log q)/2 − (log π)/2 + ½ ψ((s+κ)/2)`. -/
theorem logDeriv_arch {q κ : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun z : ℂ => (q : ℂ) ^ (z / 2) * Complex.Gammaℝ (z + κ)) s =
      (Real.log q : ℂ) / 2 +
        (-(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma ((s + κ) / 2)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hκre : 0 < (s + (κ : ℂ)).re := by simp; linarith
  have hGd : DifferentiableAt ℂ Complex.Gammaℝ (s + κ) :=
    (Gammaℝ_differentiableOn _ hκre).differentiableAt (isOpen_rightHalfPlane.mem_nhds hκre)
  rw [logDeriv_mul (f := fun z : ℂ => (q : ℂ) ^ (z / 2)) (g := fun z : ℂ => Complex.Gammaℝ (z + κ)) s
      (by simp [Complex.cpow_eq_zero_iff, hq0]) (Complex.Gammaℝ_ne_zero_of_re_pos hκre)
      (DifferentiableAt.const_cpow (by fun_prop) (Or.inl hq0)) (Gammaℝ_shift_differentiableAt hκ hs),
    show (fun z : ℂ => (q : ℂ) ^ (z / 2)) = fun z => (q : ℂ) ^ ((1 / 2 : ℂ) * z) from
      funext fun z => by congr 1; ring,
    logDeriv_const_cpow_mul hq,
    show (fun z : ℂ => Complex.Gammaℝ (z + κ)) = Complex.Gammaℝ ∘ fun z : ℂ => z + (κ : ℂ) from rfl,
    logDeriv_comp (g := fun z : ℂ => z + (κ : ℂ)) (x := s) hGd (by fun_prop), logDeriv_Gammaℝ hκre, deriv_add_const, deriv_id'', mul_one]
  ring

theorem re_logDeriv_arch_half {q κ : ℝ} (hq : 0 < q) (hκ : 0 ≤ κ) (t : ℝ) :
    (logDeriv (fun s : ℂ => (q : ℂ) ^ (s / 2) * Complex.Gammaℝ (s + κ)) (1 / 2 + t * I)).re =
      Real.log (q / Real.pi) / 2 +
        (1 / 2) * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + Complex.I * t / 2)).re := by
  rw [logDeriv_arch hq hκ (by simp),
    show ((1 : ℂ) / 2 + t * I + κ) / 2 = 1 / 4 + (κ : ℂ) / 2 + Complex.I * t / 2 by ring,
    Real.log_div hq.ne' Real.pi_ne_zero]
  simp only [Complex.add_re, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re,
    Complex.neg_re, Complex.mul_re, Complex.one_re, Complex.one_im]
  ring

/-- on the critical line: Re(logDeriv Γℝ(½+it)) = π·μ(t). -/
theorem re_logDeriv_Gammaℝ_half (t : ℝ) :
    (logDeriv Complex.Gammaℝ (1/2 + t * I)).re = Real.pi * mu t := by
  rw [logDeriv_Gammaℝ (by simp), show ((1:ℂ)/2 + t * I) / 2 = 1 / 4 + Complex.I * t / 2 by ring, mu]
  simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.mul_re,
    Complex.one_re]
  have hπ := Real.pi_ne_zero
  field_simp; simp; ring

/-- Generic Cauchy–Goursat contour move from the right half-contour to the critical line
`Re s = 1/2`: for any `F` holomorphic on `Re s > 0`,
`(1/π) · Im (halfContour F T₁ T₂) = (1/π) · ∫_{T₁}^{T₂} Re (F (1/2 + it)) dt`. -/
theorem halfContour_im_eq_integral_re_half {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F rightHalfPlane) (T₁ T₂ : ℝ) :
    (1 / Real.pi) * (halfContour F T₁ T₂).im =
      (1 / Real.pi) * ∫ y : ℝ in T₁..T₂, (F (1 / 2 + y * I)).re := by
  have hCG := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F (1/2 + T₁ * I) (2 + T₂ * I)
    (hF.mono (by
      have hrect : (Set.uIcc (1/2:ℝ) 2 ×ℂ Set.uIcc T₁ T₂) ⊆ rightHalfPlane := fun s ⟨hre, _⟩ => by
        rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hre; show 0 < s.re; linarith [hre.1]
      simpa using hrect))
  simp only [add_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, one_im, mul_im, zero_add, div_ofNat_re, div_ofNat_im, zero_div,
    re_ofNat, im_ofNat] at hCG
  have hhc : halfContour F T₁ T₂ = I * ∫ y : ℝ in T₁..T₂, F (1/2 + y * I) := by
    unfold halfContour
    simp only [smul_eq_mul, show ((1/2 : ℝ) : ℂ) = (1/2 : ℂ) by norm_num] at hCG
    linear_combination hCG
  rw [hhc, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add,
    show ((∫ y : ℝ in T₁..T₂, F (1/2 + y * I)).re) = ∫ y : ℝ in T₁..T₂, (F (1/2 + y * I)).re from
      (Complex.reCLM.intervalIntegral_comp_comm ((hF.continuousOn.comp_continuous
        (by fun_prop : Continuous fun y : ℝ => ((1:ℂ)/2 + y * I))
        (fun y => by show 0 < ((1:ℂ)/2 + y * I).re; simp)).intervalIntegrable _ _)).symm]

/-- (M4) the Γ-side identity: for 0 < T₁ and any T₂,
(1/π)·Im(halfContour (logDeriv Γℝ) T₁ T₂) = ∫_{T₁}^{T₂} μ. -/
theorem gamma_side {T₁ T₂ : ℝ} (_h0 : 0 < T₁) (_h0' : 0 < T₂) :
    (1 / Real.pi) * (halfContour (logDeriv Complex.Gammaℝ) T₁ T₂).im = ∫ t in T₁..T₂, mu t := by
  rw [halfContour_im_eq_integral_re_half logDeriv_Gammaℝ_differentiableOn]
  simp_rw [re_logDeriv_Gammaℝ_half]; rw [intervalIntegral.integral_const_mul]; field_simp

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
  have h1 : |μ τ - (1 / (2 * Real.pi)) * Real.log (scale * τ / (2 * Real.pi))| ≤ C := by
    have := hst τ (by rwa [abs_of_pos hτ0])
    rw [abs_of_pos hτ0] at this
    exact this.trans (div_le_self hC (by nlinarith))
  set L : ℝ := Real.log (scale * (τ + 3)) with hLdef
  have hL1 : 1 ≤ L :=
    (Real.le_log_iff_exp_le (by nlinarith : (0 : ℝ) < scale * (τ + 3))).mpr (by nlinarith [Real.exp_one_lt_d9])
  have hlog_hi : Real.log (scale * τ / (2 * Real.pi)) ≤ L :=
    Real.log_le_log (by positivity : 0 < scale * τ / (2 * Real.pi))
      ((div_le_iff₀ (by positivity)).mpr ((by nlinarith : scale * τ ≤ scale * (τ + 3)).trans
        (le_mul_of_one_le_right (by nlinarith) (by linarith [Real.pi_gt_three]))))
  have hlog_lo : -(2 * L) ≤ Real.log (scale * τ / (2 * Real.pi)) := by
    rw [Real.log_div (by positivity) (by positivity)]
    linarith [hLdef, Real.log_nonneg (by nlinarith : (1 : ℝ) ≤ scale * τ),
      (Real.log_le_log (by positivity : (0 : ℝ) < 2 * Real.pi) (by nlinarith [Real.pi_lt_d2] : 2 * Real.pi ≤ (4 : ℝ) ^ 2)).trans_eq
        (show Real.log ((4 : ℝ) ^ 2) = 2 * Real.log 4 by rw [Real.log_pow]; norm_num),
      Real.log_le_log (by norm_num : (0 : ℝ) < 4) (by nlinarith : (4 : ℝ) ≤ scale * (τ + 3))]
  have habs_M : |(1 / (2 * Real.pi)) * Real.log (scale * τ / (2 * Real.pi))| ≤ 2 * L := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    exact (mul_le_mul_of_nonneg_right ((div_le_one (by positivity)).mpr (by nlinarith [Real.pi_gt_three]))
      (abs_nonneg _)).trans (by rw [one_mul]; exact abs_le.mpr ⟨hlog_lo, by linarith⟩)
  have htri := abs_add_le (μ τ - (1 / (2 * Real.pi)) * Real.log (scale * τ / (2 * Real.pi)))
    ((1 / (2 * Real.pi)) * Real.log (scale * τ / (2 * Real.pi)))
  rw [sub_add_cancel] at htri
  nlinarith

/-- |μ(τ)| ≪ log(τ+3) for τ ≥ 1, from H-Γ's Stirling field. -/
theorem mu_le_log (hΓ : Zeta23.GammaFacts) : ∃ C : ℝ, 0 < C ∧ ∀ τ : ℝ, 1 ≤ τ →
    |mu τ| ≤ C * Real.log (τ + 3) := by
  obtain ⟨C₀, hC₀⟩ := hΓ.stirling
  exact ⟨|C₀| + 2, by positivity, fun τ hτ => by
    simpa [one_mul] using mu_le_log_of_stirling (μ := mu) (scale := 1) (C := |C₀|) le_rfl (abs_nonneg _)
      (fun t ht => by simpa [one_mul] using (hC₀ t ht).trans (by gcongr; exact le_abs_self _)) τ hτ⟩

end Zeta23.RvM
