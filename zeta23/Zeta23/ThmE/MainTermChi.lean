/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/MainTermChi.lean — the main term of N_χ(T,2T) (a piece of H-RvM(χ), see
Zeta23/ThmE/RvMChi.lean).
  |N_χ(T,2T) − (T/2π)·ell1q q T| ≤ C log T   (T ≥ T₀; C, T₀ depend on q).
The analogue of the RvM MainTerm.lean assembly for L(s,χ), with Λ_sym = completedLSym
(CountByIntegralChi/FoldChi), Γ/conductor side = gammaSideChi, Backlund for L (BacklundChi),
local count = localCountChi.

The assembly is proved once, q-uniformly (`mainChi_uniform_aux`, absolute constants, log scale
log(q(T+2))); the per-χ headline `mainChi` is its corollary.
-/
import Zeta23.ThmE.LocalCountChi
import Zeta23.ThmE.GammaSideChi
import Zeta23.ThmE.FoldChi
import Zeta23.Assembly
import Zeta23.ThmE.ReZeroCountChi
import Zeta23.ThmE.GammaFactsChiProof

open Complex Set DirichletCharacter MeasureTheory

noncomputable section

namespace Zeta23
namespace ThmE

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-! ### window helpers -/

/-- zero-free ordinates for L are dense: every [a, a+1] contains one. -/
lemma exists_goodHeightL (hq : 1 < q) (hprim : χ.IsPrimitive) (a : ℝ) :
    ∃ T ∈ Set.Icc a (a + 1), GoodHeightL χ T := by
  have hs : LSeam χ := LSeam_of hq hprim
  have hfin : (zerosInL χ (a - 1) (a + 2)).Finite := by
    have := (LZeros hs).window_finite (a - 1) (a + 2)
    refine this.subset ?_
    rintro ρ ⟨hρ, h1, h2⟩
    exact ⟨by rwa [LZeros_carrier], h1, h2⟩
  have hSfin : ((fun ρ : ℂ => ρ.im) '' zerosInL χ (a - 1) (a + 2)).Finite := hfin.image _
  have hinf : (Set.Icc a (a + 1)).Infinite := Set.Icc_infinite (by linarith)
  obtain ⟨T, hTd⟩ := (hinf.sdiff hSfin).nonempty
  obtain ⟨hT, hTnot⟩ := hTd
  refine ⟨T, hT, fun ρ hρ him => hTnot ?_⟩
  refine ⟨ρ, ⟨hρ, ?_, ?_⟩, him⟩
  · rw [him]; linarith [hT.1]
  · rw [him]; linarith [hT.2]

/-! ### the split along the half-contour -/

/-- L(σ + iT) ≠ 0 on the horizontal segment [1/2, 2] at a zero-free ordinate. -/
private lemma LFunction_ne_zero_on_segment' (hq : 1 < q) (hprim : χ.IsPrimitive) {T σ : ℝ}
    (hσ : (1/2:ℝ) ≤ σ) (hgood : GoodHeightL χ T) : χ.LFunction ((σ:ℂ) + T * I) ≠ 0 := by
  have hχ1 := ne_one_of_primitive hq hprim
  intro h0
  rcases lt_or_ge σ 1 with hσ1 | hσ1
  · exact hgood _ ⟨h0, by simpa using (by linarith : (0:ℝ) < σ), by simpa using hσ1⟩ (by simp)
  · exact LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by simpa using hσ1) h0

/-- continuity of logDeriv L along a segment avoiding zeros (parametrised). -/
lemma continuousOn_logDeriv_LFunction (hχ1 : χ ≠ 1) {S : Set ℂ}
    (hS : ∀ s ∈ S, χ.LFunction s ≠ 0) : ContinuousOn (logDeriv χ.LFunction) S := by
  intro s hs
  apply ContinuousAt.continuousWithinAt
  have hd : DifferentiableAt ℂ χ.LFunction s := differentiable_LFunction hχ1 s
  have hderiv : ContinuousAt (deriv χ.LFunction) s := by
    have : AnalyticAt ℂ χ.LFunction s := (differentiable_LFunction hχ1).analyticAt s
    exact (this.deriv).continuousAt
  exact (hderiv.div (hd.continuousAt) (hS s hs))

set_option maxHeartbeats 800000 in
/-- the half-contour split: logDeriv Λ_sym = logDeriv L + logDeriv arch along L. -/
lemma halfContourChi_split (hq : 1 < q) (hprim : χ.IsPrimitive) {κ : ℕ}
    (hκdef : ∀ s, gammaFactor χ s = Complex.Gammaℝ (s + κ)) {T₁ T₂ : ℝ}
    (_h1 : 1 ≤ T₁) (_h12 : T₁ ≤ T₂) (hg1 : GoodHeightL χ T₁) (hg2 : GoodHeightL χ T₂) :
    RvM.halfContour (logDeriv (completedLSym χ)) T₁ T₂ =
      RvM.halfContour (logDeriv χ.LFunction) T₁ T₂ +
        RvM.halfContour (logDeriv (archChi q κ)) T₁ T₂ := by
  have hχ1 := ne_one_of_primitive hq hprim
  -- pointwise split on Re s ∈ [1/2, 2] with L s ≠ 0
  have hpt : ∀ s : ℂ, (1/2:ℝ) ≤ s.re → 0 < s.re → χ.LFunction s ≠ 0 →
      logDeriv (completedLSym χ) s = logDeriv χ.LFunction s + logDeriv (archChi q κ) s := by
    intro s hσ hσ0 hL
    have h := logDeriv_completedLSym_split hq hχ1 hσ0 hL
    rw [h]
    congr 1
    have : (fun z => (q:ℂ)^(z/2) * gammaFactor χ z) = archChi q κ := by
      funext z
      rw [hκdef z]
      rfl
    rw [this]
  -- segment-wise equality of the three integrals
  have hhor : ∀ T : ℝ, GoodHeightL χ T →
      (∫ σ in (1/2:ℝ)..2, logDeriv (completedLSym χ) ((σ:ℂ) + T * I))
        = (∫ σ in (1/2:ℝ)..2, logDeriv χ.LFunction ((σ:ℂ) + T * I))
          + ∫ σ in (1/2:ℝ)..2, logDeriv (archChi q κ) ((σ:ℂ) + T * I) := by
    intro T hgood
    have hcongr : ∀ σ ∈ Set.uIcc (1/2:ℝ) 2,
        logDeriv (completedLSym χ) ((σ:ℂ) + T * I)
          = logDeriv χ.LFunction ((σ:ℂ) + T * I) + logDeriv (archChi q κ) ((σ:ℂ) + T * I) := by
      intro σ hσ
      rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hσ
      exact hpt _ (by simpa using hσ.1) (by simp; linarith [hσ.1])
        (LFunction_ne_zero_on_segment' hq hprim hσ.1 hgood)
    rw [intervalIntegral.integral_congr hcongr]
    apply intervalIntegral.integral_add
    · apply ContinuousOn.intervalIntegrable
      apply (continuousOn_logDeriv_LFunction hχ1 (S := {s : ℂ | (1/2:ℝ) ≤ s.re ∧ s.im = T ∧
          χ.LFunction s ≠ 0}) (fun s hs => hs.2.2)).comp (by fun_prop : Continuous fun σ : ℝ =>
          (σ:ℂ) + T * I).continuousOn ?_
      intro σ hσ
      rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hσ
      exact ⟨by simpa using hσ.1, by simp, LFunction_ne_zero_on_segment' hq hprim hσ.1 hgood⟩
    · apply ContinuousOn.intervalIntegrable
      apply ((logDeriv_archChi_differentiableOn q κ).continuousOn.comp
        (by fun_prop : Continuous fun σ : ℝ => (σ:ℂ) + T * I).continuousOn ?_)
      intro σ hσ
      rw [Set.uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hσ
      show (0:ℝ) < ((σ:ℂ) + T * I).re
      simp
      linarith [hσ.1]
  have hvert :
      (∫ t in T₁..T₂, logDeriv (completedLSym χ) ((2:ℂ) + t * I))
        = (∫ t in T₁..T₂, logDeriv χ.LFunction ((2:ℂ) + t * I))
          + ∫ t in T₁..T₂, logDeriv (archChi q κ) ((2:ℂ) + t * I) := by
    have hcongr : ∀ t ∈ Set.uIcc T₁ T₂,
        logDeriv (completedLSym χ) ((2:ℂ) + t * I)
          = logDeriv χ.LFunction ((2:ℂ) + t * I) + logDeriv (archChi q κ) ((2:ℂ) + t * I) := by
      intro t ht
      have hre2 : ((2:ℂ) + t * I).re = 2 := by simp
      exact hpt _ (by rw [hre2]; norm_num) (by rw [hre2]; norm_num)
        (LFunction_ne_zero_of_two_le_re (by rw [hre2]))
    rw [intervalIntegral.integral_congr hcongr]
    apply intervalIntegral.integral_add
    · apply ContinuousOn.intervalIntegrable
      apply (continuousOn_logDeriv_LFunction hχ1 (S := {s : ℂ | s.re = 2})
        (fun s hs => LFunction_ne_zero_of_two_le_re (by rw [hs]))).comp
        (by fun_prop : Continuous fun t : ℝ => (2:ℂ) + t * I).continuousOn ?_
      intro t ht
      show ((2:ℂ) + t * I).re = 2
      simp
    · apply ContinuousOn.intervalIntegrable
      apply ((logDeriv_archChi_differentiableOn q κ).continuousOn.comp
        (by fun_prop : Continuous fun t : ℝ => (2:ℂ) + t * I).continuousOn ?_)
      intro t ht
      show (0:ℝ) < ((2:ℂ) + t * I).re
      simp
  unfold RvM.halfContour
  rw [hhor T₁ hg1, hhor T₂ hg2, hvert]
  ring

/-! ### The q-UNIFORM assembly (absolute constants) -/

/-- q-uniform |μ_χ| ≤ (C+2)·log(q(τ+3)) for τ ≥ 1, from `RvM.mu_le_log_of_stirling`. -/
theorem muq_le_log_uniform {κ q : ℕ} [NeZero q] {C : ℝ} (hC : 0 ≤ C)
    (hst : ∀ τ : ℝ, 1 ≤ |τ| →
      |muq κ q τ - (1 / (2 * Real.pi)) * Real.log (q * |τ| / (2 * Real.pi))| ≤ C / τ ^ 2)
    (hq1 : 1 ≤ q) : ∀ τ : ℝ, 1 ≤ τ →
    |muq κ q τ| ≤ (C + 2) * Real.log ((q : ℝ) * (τ + 3)) :=
  RvM.mu_le_log_of_stirling (by exact_mod_cast hq1) hC hst

/-- q-uniform main-term assembly, parametric in the uniform Backlund and H-Γ(χ)-bounded inputs
(delegates to `Zeta23.RvM.rvM_main_scaled`). -/
theorem mainChi_uniform_aux
    (hBack : ∃ C : ℝ, ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ T : ℝ, (∀ ρ, IsNontrivialZeroL χ ρ → ρ.im ≠ T) →
        |(∫ σ in (1 / 2 : ℝ)..2, logDeriv χ.LFunction (σ + T * I)).im|
          ≤ C * Real.log (q * (|T| + 3)))
    (hΓ : ∃ C : ℝ, ∀ (κ q : ℕ), κ ≤ 1 → 1 ≤ q → GammaFactsChiBounded κ q C) :
    ∃ A T₀ : ℝ, 0 < A ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ T : ℝ, T₀ ≤ T →
      |(NcountL χ T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1q q T|
        ≤ A * Real.log (q * (T + 2)) := by
  obtain ⟨CB, hB⟩ := hBack
  obtain ⟨CΓ, hΓall⟩ := hΓ
  obtain ⟨A₀, hA₀1, hA₀⟩ := localCountChi_uniform_proof
  set CM : ℝ := |CΓ| + 2 with hCM
  refine ⟨4 * |CB| + Real.pi + 4 * A₀ + 4 * CM + |CΓ|, max 4 (|CΓ| + 1), by positivity, ?_⟩
  intro q _ χ hq1 hprim T hT
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq1 hprim
  have hs : LSeam χ := LSeam_of hq1 hprim
  obtain ⟨κ, hκ1, hκdef⟩ : ∃ κ : ℕ, κ ≤ 1 ∧ ∀ s, gammaFactor χ s = Complex.Gammaℝ (s + κ) := by
    rcases χ.even_or_odd with he | ho
    · exact ⟨0, by norm_num, fun s => by rw [he.gammaFactor_def]; norm_num⟩
    · exact ⟨1, le_rfl, fun s => by rw [ho.gammaFactor_def]; norm_num⟩
  have hΓb := hΓall κ q hκ1 hq1.le
  have hμle := muq_le_log_uniform (abs_nonneg CΓ)
    (fun τ hτ => (hΓb.stirling τ hτ).trans (by gcongr; exact le_abs_self _)) hq1.le
  have hmain := RvM.rvM_main_scaled (LZeros hs) (GoodHeightL χ) (completedLSym χ) (muq κ q) (ell1q q)
    (scale := (q : ℝ)) (a₀ := 0) (CY := |CB|) (KY := Real.pi) (TY := 0) (A₀ := A₀) (CM := CM)
    (Cμ := CΓ) (Tμ := |CΓ|) (by exact_mod_cast hq1.le) le_rfl (abs_nonneg _) Real.pi_pos.le
    (by linarith) (by positivity)
    (fun a _ => exists_goodHeightL hq1 hprim a)
    (fun T₁ T₂ _ h12 hg1 hg2 => by
      rw [LZeros_N]; exact NcountL_eq_im_halfContour hq1 hprim h12.le hg1 hg2)
    (fun T₁ T₂ h1 h12 hg1 hg2 => by
      have h1T₁ : 1 ≤ T₁ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h1)
      have hsplit := halfContourChi_split hq1 hprim hκdef h1T₁ h12.le hg1 hg2
      have hgam := gammaSideChi q κ (T₁ := T₁) (T₂ := T₂) (by linarith) (by linarith)
      have hsub : (RvM.halfContour (logDeriv (completedLSym χ)) T₁ T₂).im - Real.pi * ∫ t in T₁..T₂, muq κ q t
          = (RvM.halfContour (logDeriv χ.LFunction) T₁ T₂).im := by
        rw [hsplit, Complex.add_im, ← hgam]; field_simp [Real.pi_ne_zero]; ring
      rw [hsub]
      have hbk : ∀ t : ℝ, GoodHeightL χ t →
          |(∫ σ in (1 / 2 : ℝ)..2, logDeriv χ.LFunction (σ + t * I)).im|
            ≤ |CB| * Real.log ((q : ℝ) * (|t| + 3)) := fun t hgt => by
        have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1.le
        exact (hB q χ hχ1 t hgt).trans (mul_le_mul_of_nonneg_right (le_abs_self CB)
          (Real.log_nonneg (by nlinarith [abs_nonneg t])))
      exact RvM.abs_im_halfContour_le (hbk T₁ hg1) (hbk T₂ hg2) (vertical_twoChi hχ1 T₁ T₂))
    (fun t => by rw [LZeros_N]; exact hA₀ q χ hq1 hprim t)
    hΓb.smooth.continuous hμle (fun T' hT' => hΓb.int_mu T' (by linarith [le_abs_self CΓ]))
    T (by
      have hT4 : 4 ≤ T := le_trans (le_max_left _ _) hT
      have hTΓ : |CΓ| + 1 ≤ T := le_trans (le_max_right _ _) hT
      exact max_le (max_le (max_le (by linarith) hTΓ) hT4) (by linarith))
  simpa only [LZeros_N] using hmain


/-! ### Per-χ main term (from the q-uniform assembly) -/

/-- **Main term for N_χ(T,2T)** (per-χ constant; from `mainChi_uniform_aux` instantiated with the q-uniform
Backlund bound and the bounded H-Γ(χ) facts: log(q(T+2)) ≤ (log q + log 2 + 1)·log T for T ≥ 3). -/
theorem mainChi (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(NcountL χ T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1q q T| ≤ C * Real.log T := by
  obtain ⟨A, T₀, hA, h⟩ := mainChi_uniform_aux backlund_horizontalChi_uniform GammaChi.gammaFactsChi_uniform
  have hq0 : (0:ℝ) < (q:ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.le)
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  refine ⟨A * (Real.log q + Real.log 2 + 1), max T₀ 3, fun T hT => ?_⟩
  have hT3 : (3:ℝ) ≤ T := (le_max_right _ _).trans hT
  have hT0 : (0:ℝ) < T := by linarith
  have hlogT : 1 ≤ Real.log T := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos 1)
    have := Real.exp_one_lt_d9; linarith
  have hsplit : Real.log (q * (T + 2)) ≤ Real.log q + Real.log 2 + Real.log T := by
    rw [Real.log_mul hq0.ne' (by linarith)]
    have : Real.log (T + 2) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_mul two_ne_zero hT0.ne'] at this
    linarith
  calc |(NcountL χ T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1q q T|
      ≤ A * Real.log (q * (T + 2)) := h q χ hq hprim T ((le_max_left _ _).trans hT)
    _ ≤ A * (Real.log q + Real.log 2 + Real.log T) := mul_le_mul_of_nonneg_left hsplit hA.le
    _ ≤ A * ((Real.log q + Real.log 2 + 1) * Real.log T) := by
        apply mul_le_mul_of_nonneg_left _ hA.le; nlinarith
    _ = A * (Real.log q + Real.log 2 + 1) * Real.log T := by ring

end ThmE
end Zeta23
