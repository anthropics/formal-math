/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/MainTerm.lean — the main term N(T,2T) = (T/2π)·ell1 T + O(log T).
The statements here are assembled into Zeta23.RvM.riemannVonMangoldt in Zeta23/RvM/Statement.lean.

Inputs (from other files):
 * Zeta23.RvM.zetaZeroConfig_local_count (LocalCount.lean, proved): local count.
 * Zeta23/Analytic/RectangleLogDeriv.lean: ∮_{∂Rect} g·f'/f = 2πi Σ m_ρ g(ρ) (PNT+ RectangleIntegral'
   conventions) — use with g ≡ 1, f = completedRiemannZeta (or riemannZeta·Gammaℝ) on [−1,2]×[T₁,T₂]
   (mind Λ's poles at s = 0, 1: for T₁ > 0 the rectangle avoids them).
 * Zeta23/WeilEF/XiLogDeriv.lean: logDeriv Λ = logDeriv ζ + logDeriv Gammaℝ (Re s > 0, away from
   zeros/pole); conj-symmetry Λ(conj s) = conj Λ(s); Λ(1−s) = Λ(s) (Mathlib completedRiemannZeta_one_sub).
 * Zeta23/RvM/Backlund.lean: backlund_horizontal (∃ C T₀, ∀ T ≥ T₀, GoodHeight T →
   |Im ∫_{1/2}^{2} ζ'/ζ(σ+iT) dσ| ≤ C log T) and vertical_two (|Im ∫_{T₁}^{T₂} ζ'/ζ(2+it)·i dt| ≤ 2 log 3).
 * Zeta23/RvM/GammaSide.lean: gamma_side : 0 < T₁ ≤ T₂ → (1/π)·(halfContour (logDeriv Gammaℝ) T₁ T₂).im
   = ∫ t in T₁..T₂, mu t.
 * GammaFacts.int_mu, GammaFacts.stirling (μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²) ⇒ μ ≪ log on [T−1,2T+1]).
The assembly is proved once as the constant-parametric `rvM_main_param`; `rvM_main_aux` /
`rvM_main` are its ∃-corollaries; MainTermExplicit.lean keeps only the numeric inputs and `rvM_main_explicit`.
-/
import Zeta23.RvM.GammaSide
import Zeta23.RvM.Backlund
import Zeta23.RvM.Fold

open Complex MeasureTheory

attribute [-instance] LieAlgebra.ofAssociativeAlgebra

noncomputable section

namespace Zeta23.RvM


/-- (M2)+(M3): the folded argument principle. For zero-free ordinates 1 ≤ T₁ < T₂:
N(T₁,T₂) = (1/π)·Im ∫_L Λ'/Λ ds, L the right half-contour.  [Tit86 §9.3; fold by Λ(1−s̄) = conj Λ(s)] -/
theorem N_eq_halfContour_completedZeta {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁) (h12 : T₁ < T₂)
    (hg1 : GoodHeight T₁) (hg2 : GoodHeight T₂) :
    (Ncount T₁ T₂ : ℝ) = (1 / Real.pi) * (halfContour (logDeriv completedRiemannZeta) T₁ T₂).im :=
  Ncount_eq_im_halfContour h1 h12 hg1 hg2

/-- logDeriv ζ is continuous at good points. -/
private lemma continuousAt_logDeriv_zeta {s : ℂ} (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    ContinuousAt (logDeriv riemannZeta) s := by
  have ha := Zeta23.WeilEF.analyticAt_riemannZeta hs1
  exact (ha.deriv.continuousAt).div ha.continuousAt hζ

private lemma continuousAt_logDeriv_Gammaℝ {s : ℂ} (hre : 0 < s.re) :
    ContinuousAt (logDeriv Complex.Gammaℝ) s := by
  have ha := Zeta23.WeilEF.analyticAt_Gammaℝ hre
  exact (ha.deriv.continuousAt).div ha.continuousAt (Gammaℝ_ne_zero_of_re_pos hre)

/-- Split an interval integral along a continuous path when `F = G + H` and `G, H` are continuous. -/
lemma integral_split_along {F G H : ℂ → ℂ} {γ : ℝ → ℂ} (hγ : Continuous γ) {a b : ℝ}
    (heq : ∀ t ∈ Set.uIcc a b, F (γ t) = G (γ t) + H (γ t))
    (hG : ∀ t ∈ Set.uIcc a b, ContinuousAt G (γ t))
    (hH : ∀ t ∈ Set.uIcc a b, ContinuousAt H (γ t)) :
    (∫ t in a..b, F (γ t)) = (∫ t in a..b, G (γ t)) + ∫ t in a..b, H (γ t) := by
  rw [intervalIntegral.integral_congr heq]
  exact intervalIntegral.integral_add
    (ContinuousOn.intervalIntegrable fun t ht => ((hG t ht).comp hγ.continuousAt).continuousWithinAt)
    (ContinuousOn.intervalIntegrable fun t ht => ((hH t ht).comp hγ.continuousAt).continuousWithinAt)

/-- Generic additivity of `halfContour`: if `F = G + H` with `G, H` continuous along the three
segments of the right half-contour, then `halfContour F = halfContour G + halfContour H`. -/
theorem halfContour_add_of {F G H : ℂ → ℂ} {T₁ T₂ : ℝ}
    (hhor₁ : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
      F (σ + T₁ * I) = G (σ + T₁ * I) + H (σ + T₁ * I) ∧
        ContinuousAt G (σ + T₁ * I) ∧ ContinuousAt H (σ + T₁ * I))
    (hhor₂ : ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
      F (σ + T₂ * I) = G (σ + T₂ * I) + H (σ + T₂ * I) ∧
        ContinuousAt G (σ + T₂ * I) ∧ ContinuousAt H (σ + T₂ * I))
    (hvert : ∀ t ∈ Set.uIcc T₁ T₂,
      F (2 + t * I) = G (2 + t * I) + H (2 + t * I) ∧
        ContinuousAt G (2 + t * I) ∧ ContinuousAt H (2 + t * I)) :
    halfContour F T₁ T₂ = halfContour G T₁ T₂ + halfContour H T₁ T₂ := by
  have hhor : ∀ {T : ℝ},
      (∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
        F (σ + T * I) = G (σ + T * I) + H (σ + T * I) ∧
          ContinuousAt G (σ + T * I) ∧ ContinuousAt H (σ + T * I)) →
      (∫ σ in (1 / 2 : ℝ)..2, F (σ + T * I)) =
        (∫ σ in (1 / 2 : ℝ)..2, G (σ + T * I)) + ∫ σ in (1 / 2 : ℝ)..2, H (σ + T * I) := by
    intro T hT
    have hT' : ∀ σ ∈ Set.uIcc (1 / 2 : ℝ) 2,
        F (σ + T * I) = G (σ + T * I) + H (σ + T * I) ∧
          ContinuousAt G (σ + T * I) ∧ ContinuousAt H (σ + T * I) := by
      rwa [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 2)]
    exact integral_split_along (Complex.continuous_ofReal.add continuous_const)
      (fun σ hσ => (hT' σ hσ).1) (fun σ hσ => (hT' σ hσ).2.1) (fun σ hσ => (hT' σ hσ).2.2)
  have hv : (∫ t in T₁..T₂, F (2 + t * I)) =
      (∫ t in T₁..T₂, G (2 + t * I)) + ∫ t in T₁..T₂, H (2 + t * I) :=
    integral_split_along (γ := fun t : ℝ => (2 : ℂ) + t * I) (by fun_prop)
      (fun t ht => (hvert t ht).1) (fun t ht => (hvert t ht).2.1) (fun t ht => (hvert t ht).2.2)
  unfold halfContour
  rw [hhor hhor₁, hhor hhor₂, hv]
  ring

theorem halfContour_completedZeta_split {T₁ T₂ : ℝ} (h1 : 1 ≤ T₁) (h12 : T₁ < T₂)
    (hg1 : GoodHeight T₁) (hg2 : GoodHeight T₂) :
    halfContour (logDeriv completedRiemannZeta) T₁ T₂ =
      halfContour (logDeriv riemannZeta) T₁ T₂ + halfContour (logDeriv Complex.Gammaℝ) T₁ T₂ := by
  have hpt : ∀ {s : ℂ}, s ≠ 1 → riemannZeta s ≠ 0 → 0 < s.re →
      logDeriv completedRiemannZeta s = logDeriv riemannZeta s + logDeriv Complex.Gammaℝ s ∧
        ContinuousAt (logDeriv riemannZeta) s ∧ ContinuousAt (logDeriv Complex.Gammaℝ) s :=
    fun hs1 hζ hre =>
      ⟨by rw [Zeta23.WeilEF.logDeriv_completedZeta _ hs1 hζ hre]; ring,
        continuousAt_logDeriv_zeta hs1 hζ, continuousAt_logDeriv_Gammaℝ hre⟩
  have hhor : ∀ {T : ℝ}, 1 ≤ T → GoodHeight T → ∀ σ ∈ Set.Icc (1 / 2 : ℝ) 2,
      logDeriv completedRiemannZeta (σ + T * I) =
        logDeriv riemannZeta (σ + T * I) + logDeriv Complex.Gammaℝ (σ + T * I) ∧
      ContinuousAt (logDeriv riemannZeta) (σ + T * I) ∧
      ContinuousAt (logDeriv Complex.Gammaℝ) (σ + T * I) := fun {T} hT hg σ hσ => by
    have hre : 0 < ((σ : ℂ) + T * I).re := by simp; linarith [hσ.1]
    obtain ⟨hs1, hζ⟩ := path_point_facts hre (by simpa using hT) (by simpa using hg)
    exact hpt hs1 hζ hre
  exact halfContour_add_of (hhor h1 hg1) (hhor (by linarith) hg2) fun t _ =>
    hpt (two_add_mul_I_ne_one t) (riemannZeta_ne_zero_of_one_le_re (by simp)) (by simp)


/-- Zero-free ordinates are dense enough: every interval [a, a+1] (a ≥ 0) contains one
(finitely many ordinates per window, Zeta23.zerosIn_finite). -/
theorem exists_goodHeight (a : ℝ) : ∃ T ∈ Set.Icc a (a + 1), GoodHeight T := by
  have hfin : ((fun ρ : ℂ => ρ.im) '' zerosIn a (a + 1)).Finite :=
    (zerosIn_finite a (a + 1)).image _
  have hinf : (Set.Ioo a (a + 1)).Infinite := Set.Ioo_infinite (by linarith)
  obtain ⟨T, hT⟩ := (hinf.sdiff hfin).nonempty
  obtain ⟨hT, hTnot⟩ := hT
  refine ⟨T, ⟨hT.1.le, hT.2.le⟩, ?_⟩
  intro ρ hρ him
  apply hTnot
  refine ⟨ρ, ⟨hρ, ?_, ?_⟩, him⟩
  · rw [him]; exact hT.1
  · rw [him]; exact hT.2.le

/-! (window arithmetic Ncount_add / Ncount_mono: Zeta23/Statement/SeamClosed.lean) -/

/-- **rvM_main, parametric in all constants**: delegates to `rvM_main_scaled` at `scale = 1`. -/
theorem rvM_main_param {CB TB A₀ Cμ Tμ CM : ℝ}
    (hB : ∀ T : ℝ, TB ≤ T → (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) →
      |(∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (σ + T * I)).im| ≤ CB * Real.log T)
    (vertical_two : ∀ T₁ T₂ : ℝ,
      |(∫ t in T₁..T₂, logDeriv riemannZeta (2 + t * I) * I).im| ≤ Real.pi)
    (hA₀1 : 1 ≤ A₀) (hA₀ : ∀ t : ℝ, (Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (hCμ : ∀ T : ℝ, Tμ ≤ T →
      |(∫ τ in T..(2 * T), mu τ) - T * ell1 T / (2 * Real.pi)| ≤ Cμ / T)
    (hCM0 : 0 < CM) (hCM : ∀ τ : ℝ, 1 ≤ τ → |mu τ| ≤ CM * Real.log (τ + 3))
    (hμc : Continuous mu) :
    ∀ T : ℝ, max (max (TB + 1) (Tμ + 1)) 4 ≤ T →
      |(zetaZeroConfig.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1 T|
        ≤ (2 * (4 * |CB| + Real.pi + 4 * A₀ + 4 * CM + |Cμ|)) * Real.log T := by
  intro T hT
  have hT4 : 4 ≤ T := le_trans (le_max_right _ _) hT
  have hmain := rvM_main_scaled zetaZeroConfig GoodHeight completedRiemannZeta mu ell1
    (scale := 1) (a₀ := 0) (CY := |CB|) (KY := Real.pi) (TY := TB) (A₀ := A₀) (CM := CM)
    (Cμ := Cμ) (Tμ := Tμ) le_rfl le_rfl (abs_nonneg _) Real.pi_pos.le (by linarith) hCM0.le
    (fun a _ => exists_goodHeight a)
    (fun T₁ T₂ h1 h12 hg1 hg2 => by
      rw [zetaZeroConfig_N]; exact N_eq_halfContour_completedZeta (le_trans (le_max_right _ _) h1) h12 hg1 hg2)
    (fun T₁ T₂ h1 h12 hg1 hg2 => by
      have h1T₁ : 1 ≤ T₁ := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) h1)
      have hTBT₁ : TB ≤ T₁ := le_trans (le_max_right _ _) h1
      have hsplit := halfContour_completedZeta_split h1T₁ h12 hg1 hg2
      have hgam := gamma_side (T₁ := T₁) (T₂ := T₂) (by linarith) (by linarith)
      have hsub : (halfContour (logDeriv completedRiemannZeta) T₁ T₂).im - Real.pi * ∫ t in T₁..T₂, mu t
          = (halfContour (logDeriv riemannZeta) T₁ T₂).im := by
        rw [hsplit, Complex.add_im, ← hgam]; field_simp [Real.pi_ne_zero]; ring
      rw [hsub, one_mul, one_mul]
      have hbk : ∀ t : ℝ, 1 ≤ t → TB ≤ t → GoodHeight t →
          |(∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (σ + t * I)).im| ≤ |CB| * Real.log (|t| + 3) := by
        intro t ht1 htB hgt
        refine (hB t htB hgt).trans ?_
        have hlt : 0 ≤ Real.log t := Real.log_nonneg ht1
        have hlt' : Real.log t ≤ Real.log (|t| + 3) :=
          Real.log_le_log (by linarith) (by rw [abs_of_pos (by linarith)]; linarith)
        exact (mul_le_mul_of_nonneg_right (le_abs_self CB) hlt).trans
          (mul_le_mul_of_nonneg_left hlt' (abs_nonneg _))
      exact abs_im_halfContour_le (hbk T₁ h1T₁ hTBT₁ hg1) (hbk T₂ (by linarith) (by linarith) hg2)
        (vertical_two T₁ T₂))
    (fun t => by rw [zetaZeroConfig_N, one_mul]; exact hA₀ t)
    hμc (fun τ hτ => by rw [one_mul]; exact hCM τ hτ) hCμ
    T (max_le hT (by linarith))
  rw [one_mul] at hmain
  have hlog : Real.log (T + 2) ≤ 2 * Real.log T := by
    calc Real.log (T + 2) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; ring
  have hC0 : 0 ≤ 4 * |CB| + Real.pi + 4 * A₀ + 4 * CM + |Cμ| := by
    have := Real.pi_pos; positivity
  exact hmain.trans (by calc _ ≤ (4 * |CB| + Real.pi + 4 * A₀ + 4 * CM + |Cμ|) * (2 * Real.log T) :=
        mul_le_mul_of_nonneg_left hlog hC0
    _ = _ := by ring)

/-- The assembly, stated against the two Backlund bounds as explicit hypotheses (∃-form; from
`rvM_main_param` instantiated with the ∃-witnesses of Backlund, the local count, H-Γ's int_mu, μ ≪ log, continuity). -/
theorem rvM_main_aux (hΓ : GammaFacts)
    (backlund_horizontal : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      (∀ ρ, IsNontrivialZero ρ → ρ.im ≠ T) →
      |(∫ σ in (1 / 2 : ℝ)..2, logDeriv riemannZeta (σ + T * I)).im| ≤ C * Real.log T)
    (vertical_two : ∀ T₁ T₂ : ℝ,
      |(∫ t in T₁..T₂, logDeriv riemannZeta (2 + t * I) * I).im| ≤ Real.pi) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(zetaZeroConfig.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1 T| ≤ C * Real.log T := by
  obtain ⟨CB, TB, hB⟩ := backlund_horizontal
  obtain ⟨A₀, hA₀1, hA₀⟩ := zeta_local_zero_count
  obtain ⟨Cμ, Tμ, hCμ⟩ := hΓ.int_mu
  obtain ⟨CM, hCM0, hCM⟩ := mu_le_log hΓ
  exact ⟨_, _, rvM_main_param hB vertical_two hA₀1 hA₀ hCμ hCM0 hCM (mu_continuous hΓ)⟩

/-- (M7)+assembly: H-RvM's main clause for ζ, conditional on the Γ-facts.
[Tit86, Thm 9.4]: N(T,2T) = (T/2π)(log(T/2π) + 2 log 2 − 1) + O(log T). -/
theorem rvM_main (hΓ : GammaFacts) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |(zetaZeroConfig.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1 T| ≤ C * Real.log T :=
  rvM_main_aux hΓ backlund_horizontal vertical_two

end Zeta23.RvM
