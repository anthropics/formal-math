/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/FinalMult.lean — Theorems B and C of the paper with their stated constants 2/3 and 5/6
(the multiplicity-aware forms): running the §6 certificate on the multiplicity-aware rank–trace
inequalities of Assembly/SeamMult.lean (parameter c = 2 ⇒ N₀ˢ, c = 3 ⇒ N_d) with the SAME second
moment κ(λ) = 1/λ + λ/3 as Theorem A gives, for Mathlib's riemannZeta with NO hypotheses,

  thmB₀_mult : ∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, (2/3 − ε)·N(T,2T) ≤ N₀ˢ(T,2T)   (simple AND on the line),
  thmC₀_mult : ∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, (5/6 − ε)·N(T,2T) ≤ N_d(T,2T)    (distinct),

(Zeta23/Final.lean has the Cauchy–Schwarz forms of the same statements, with 1/2 and 3/4)
plus the fixed-λ forms (constants H(λ) = 2 − κ(λ) and G(λ) := 3/2 − κ(λ)/2) and cumulative forms.
-/
import Zeta23.Final
import Zeta23.Assembly.SeamMult
import Zeta23.ZeroSide.Final
import Zeta23.ThmD.Limit

noncomputable section

open Filter Asymptotics Topology Real RHLinalg

namespace Zeta23

open Assembly

/-- κ(λ) := 1/λ + λ/3, the second-moment constant of [eq:tr2]/[eq:ratio] (so H(λ) = 2 − κ(λ)). -/
def kfun (lam : ℝ) : ℝ := 1 / lam + lam / 3

/-- G(λ) := 3/2 − κ(λ)/2 — the c = 3 certificate constant; G(1) = 5/6. -/
def Gfun (lam : ℝ) : ℝ := 3 / 2 - kfun lam / 2

lemma Hfun_eq_two_sub_kfun (lam : ℝ) : Hfun lam = 2 - kfun lam := by
  simp only [Hfun, kfun]; ring

/-- near λ = 1: G(λ) ≥ 5/6 − (1 − λ) for 1/2 ≤ λ ≤ 1. -/
lemma Gfun_ge_near_one (lam : ℝ) (h1 : 1 / 2 ≤ lam) (h2 : lam ≤ 1) :
    5 / 6 - (1 - lam) ≤ Gfun lam := by
  simp only [Gfun, kfun]
  have h0 : 0 < lam := by linarith
  -- 5/6 − (1−λ) ≤ 3/2 − (1/λ + λ/3)/2: multiply through by λ > 0 and compare polynomials
  have key : (5 / 6 - (1 - lam)) * lam ≤ (3 / 2 - (1 / lam + lam / 3) / 2) * lam := by
    have e : (3 / 2 - (1 / lam + lam / 3) / 2) * lam = 3 / 2 * lam - 1 / 2 - lam ^ 2 / 6 := by
      field_simp; ring
    rw [e]
    nlinarith
  exact le_of_mul_le_mul_right key h0

/-- ε-form sup for G: constant 5/6 = sup_{λ<1} G(λ). -/
theorem eps_form_fiveSixths {N lower : ℝ → ℝ} (hN : ∀ T, 0 ≤ N T)
    (h : ∀ lam : ℝ, 1 / 2 ≤ lam → lam < 1 →
      EpsLowerBound (Gfun lam) lower N) :
    EpsLowerBound (5 / 6) lower N :=
  Assembly.eps_form_sup_half (fun η hη => by
    obtain ⟨lam, h1, h2, h3⟩ := Assembly.exists_lam_near_one hη
    exact ⟨lam, h1, h2, by linarith [Gfun_ge_near_one lam h1 h2.le]⟩) hN h

/-! ## The moment hypotheses from [thm:traces] (abstract zero configuration) -/

section Moments

variable (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
  (hTr : ThmTracesHyp P Z)
  (hGzGp : ∀ᶠ T in atTop, Z.Gz P T = P.Gp T)
  (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1)

/-- Abstract moment extraction from the pointwise `seamB` inequalities. -/
theorem moments_of_pt (Z : ZeroConfig) (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1)
    (cl : ℝ → ℝ) (hclO : cl =O[atTop] (fun _ => (1:ℝ))) (hclto : Tendsto cl atTop (𝓝 (kfun P.lam)))
    (hNtop : Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop)
    (hoTl : ∀ f : ℝ → ℝ, f =o[atTop] (fun T => T * l T) →
      f =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)))
    {C₁ C₂ CN : ℝ} (hC₁ : 0 < C₁)
    (hpt : ∀ᶠ T in atTop,
      |rtrace (P.hat T (Z.Gz P T)) - (Z.N T (2 * T) : ℝ)| ≤ C₁ * Real.sqrt (P.X T) / P.a T ∧
      frobSq (P.hat T (Z.Gz P T)) ≤ cl T * (Z.N T (2 * T) : ℝ) +
        cl T * (((1 + C₂ * P.calE T) / P.a T ^ 2 - 1) * (Z.N T (2 * T) : ℝ) +
          (1 + C₂ * P.calE T) / P.a T ^ 2 * (|CN| * Real.log T))) :
    (∀ δ > (0:ℝ), ∀ᶠ T in atTop, (1 - δ) * (Z.N T (2 * T) : ℝ) ≤ rtrace (P.hat T (Z.Gz P T))) ∧
    (∀ δ > (0:ℝ), ∀ᶠ T in atTop,
      frobSq (P.hat T (Z.Gz P T)) ≤ (kfun P.lam + δ) * (Z.N T (2 * T) : ℝ)) := by
  have hlam0 := hP.lam_pos
  have hlam1 : P.lam ≤ 1 := hlam.le
  have hcalE := calE_tendsto_zero P hlam0 hlam1 (zero_le_one.trans hP.one_le_w)
  set N : ℝ → ℝ := fun T => (Z.N T (2 * T) : ℝ) with hNdef
  set K : ℝ → ℝ := fun T => (1 + C₂ * P.calE T) / P.a T ^ 2 with hK
  set R₁ : ℝ → ℝ := fun T => C₁ * Real.sqrt (P.X T) / P.a T with hR₁
  set R₂ : ℝ → ℝ := fun T => cl T * ((K T - 1) * N T + K T * (|CN| * Real.log T)) with hR₂
  have o1 : R₁ =o[atTop] N :=
    isLittleO_sqrtX_div_a P hP hlam1 hC₁ (eventually_a_ge_half P hP ha) (fun hf => hoTl _ hf)
  have o2 : R₂ =o[atTop] N :=
    isLittleO_R2_of_K P hP ha hcalE hclO (fun hf => hoTl _ hf)
  refine ⟨fun δ hδ => ?_, fun δ hδ => ?_⟩
  · filter_upwards [hpt, o1.def hδ, hNtop.eventually_ge_atTop 0] with T h h1 hN0
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hN0] at h1
    have := (abs_le.mp h.1).1
    have : R₁ T ≤ δ * N T := (le_abs_self _).trans h1
    simp only [hNdef, hR₁] at *; linarith
  · have hδ2 : 0 < δ / 2 := by linarith
    filter_upwards [hpt, o2.def hδ2, hNtop.eventually_ge_atTop 0,
      hclto.eventually (eventually_le_nhds (show kfun P.lam < kfun P.lam + δ / 2 by linarith))]
      with T h h2 hN0 hcl2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hN0] at h2
    have hR₂ : R₂ T ≤ δ / 2 * N T := (le_abs_self _).trans h2
    have hclN : cl T * N T ≤ (kfun P.lam + δ / 2) * N T := mul_le_mul_of_nonneg_right hcl2 hN0
    simp only [hNdef, hK] at *; linarith [h.2]

/-- Generic trace-bounds + RvM → moment hypotheses, shared by ζ and Dirichlet L-functions. -/
theorem moments_of_traces_core (Z : ZeroConfig) (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1)
    (lam1_fn ell1_fn trG trG2 mainTr2 : ℝ → ℝ)
    (hTr1 : EvBound (fun T => trG T - P.a T * P.L T * (Z.N T (2 * T) : ℝ))
      (fun T => P.L T * Real.sqrt (P.X T)))
    (hTr2 : EvBound (fun T => trG2 T - mainTr2 T) (fun T => P.calE T * mainTr2 T))
    (hRvM : ∃ CN : ℝ, ∃ T₃ : ℝ, ∀ T ≥ T₃,
      |(Z.N T (2 * T) : ℝ) - T / (2 * Real.pi) * ell1_fn T| ≤ CN * Real.log T)
    (hell1 : ∀ᶠ T in atTop, 0 < ell1_fn T)
    (hSB : ∀ᶠ T in atTop, ∀ {C₁ C₂ CN : ℝ}, 0 < P.a T → 0 < P.L T → 0 < ell1_fn T →
      |trG T - P.a T * P.L T * (Z.N T (2 * T) : ℝ)| ≤ C₁ * (P.L T * Real.sqrt (P.X T)) →
      0 ≤ 1 + C₂ * P.calE T → trG2 T - mainTr2 T ≤ C₂ * P.calE T * mainTr2 T →
      T * ell1_fn T / (2 * Real.pi) ≤ (Z.N T (2 * T) : ℝ) + |CN| * Real.log T →
      |rtrace (P.hat T (Z.Gz P T)) - (Z.N T (2 * T) : ℝ)| ≤ C₁ * Real.sqrt (P.X T) / P.a T ∧
      frobSq (P.hat T (Z.Gz P T)) ≤ (1 / lam1_fn T + lam1_fn T / 3) * (Z.N T (2 * T) : ℝ) +
        (1 / lam1_fn T + lam1_fn T / 3) * (((1 + C₂ * P.calE T) / P.a T ^ 2 - 1) * (Z.N T (2 * T) : ℝ) +
          (1 + C₂ * P.calE T) / P.a T ^ 2 * (|CN| * Real.log T)))
    (hclO : (fun T => 1 / lam1_fn T + lam1_fn T / 3) =O[atTop] (fun _ => (1:ℝ)))
    (hclto : Tendsto (fun T => 1 / lam1_fn T + lam1_fn T / 3) atTop (𝓝 (kfun P.lam)))
    (hNtop : Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop)
    (hoTl : ∀ f : ℝ → ℝ, f =o[atTop] (fun T => T * l T) →
      f =o[atTop] (fun T => (Z.N T (2 * T) : ℝ))) :
    (∀ δ > (0:ℝ), ∀ᶠ T in atTop, (1 - δ) * (Z.N T (2 * T) : ℝ) ≤ rtrace (P.hat T (Z.Gz P T))) ∧
    (∀ δ > (0:ℝ), ∀ᶠ T in atTop,
      frobSq (P.hat T (Z.Gz P T)) ≤ (kfun P.lam + δ) * (Z.N T (2 * T) : ℝ)) := by
  have hlam0 := hP.lam_pos
  have hcalE := calE_tendsto_zero P hlam0 hlam.le (zero_le_one.trans hP.one_le_w)
  obtain ⟨C₁, hC₁, T₁, htr1⟩ := hTr1
  obtain ⟨C₂, _, T₂, htr2⟩ := hTr2
  obtain ⟨CN, T₃, hRvM'⟩ := hRvM
  have hapos := eventually_a_ge_half P hP ha
  have hcE0 : Tendsto (fun T => C₂ * P.calE T) atTop (𝓝 0) := by simpa using hcalE.const_mul C₂
  have hpt : ∀ᶠ T in atTop,
      |rtrace (P.hat T (Z.Gz P T)) - (Z.N T (2 * T) : ℝ)| ≤ C₁ * Real.sqrt (P.X T) / P.a T ∧
      frobSq (P.hat T (Z.Gz P T)) ≤ (1 / lam1_fn T + lam1_fn T / 3) * (Z.N T (2 * T) : ℝ) +
        (1 / lam1_fn T + lam1_fn T / 3) * (((1 + C₂ * P.calE T) / P.a T ^ 2 - 1) * (Z.N T (2 * T) : ℝ) +
          (1 + C₂ * P.calE T) / P.a T ^ 2 * (|CN| * Real.log T)) := by
    filter_upwards [hSB, hapos, hell1, eventually_ge_atTop T₁, eventually_ge_atTop T₂,
      eventually_ge_atTop T₃, eventually_l_pos, eventually_log_nonneg,
      hcE0.eventually (eventually_gt_nhds (show (-1:ℝ) < 0 by norm_num))]
      with T hSBT ha2 hellT hT₁ hT₂ hT₃ hl hlog hcE
    have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
    have htr2' : trG2 T - mainTr2 T ≤ C₂ * P.calE T * mainTr2 T := by
      have := htr2 T hT₂; simp only at this; rw [← mul_assoc] at this
      exact (le_abs_self _).trans this
    have hRvM'' : T * ell1_fn T / (2 * Real.pi) ≤ (Z.N T (2 * T) : ℝ) + |CN| * Real.log T := by
      have h1 := (abs_le.mp (hRvM' T hT₃)).1
      have h2 : CN * Real.log T ≤ |CN| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self _) hlog
      have h3 : T / (2 * Real.pi) * ell1_fn T = T * ell1_fn T / (2 * Real.pi) := by ring
      linarith
    exact hSBT (by linarith) hLpos hellT (htr1 T hT₁) (by linarith) htr2' hRvM''
  exact moments_of_pt Z P hP hlam ha _ hclO hclto hNtop hoTl hC₁ hpt

include H hP hlam hTr hGzGp ha in
/-- [thm:traces] + H-RvM ⟹ the two moment hypotheses of the certificate with κ = κ(λ):
tr Ĝ ≥ (1 − δ)N and ‖Ĝ‖_F² ≤ (κ(λ) + δ)N eventually, for every δ > 0. -/
theorem moments_of_traces :
    (∀ δ > (0:ℝ), ∀ᶠ T in atTop, (1 - δ) * (Z.N T (2 * T) : ℝ) ≤ rtrace (P.hat T (Z.Gz P T))) ∧
    (∀ δ > (0:ℝ), ∀ᶠ T in atTop,
      frobSq (P.hat T (Z.Gz P T)) ≤ (kfun P.lam + δ) * (Z.N T (2 * T) : ℝ)) := by
  have hlam0 := hP.lam_pos
  refine moments_of_traces_core Z P hP hlam ha P.lam1 ell1 P.trGtilde P.trGtildeSq P.mainTr2
    hTr.tr1 hTr.tr2 H.RvM.main (eventually_l_pos.mono fun _ => ell1_pos)
    (hGzGp.mono fun T hGG _ _ _ ha0 hL0 hl0 h1 hcE h2 h3 => by
      have hSB := seamB hGG ha0 hL0 hl0 h1 hcE h2 h3; exact ⟨hSB.1, by linarith [hSB.2]⟩)
    ?_ ?_ (tendsto_N_atTop Z H.RvM) (fun _ => isLittleO_N_of_isLittleO_Tl Z H.RvM)
  · refine isBigO_one_of_abs_le (C := 2 / P.lam + 1 / 3) ?_
    filter_upwards [eventually_clam_bounds P hlam0 hlam.le] with T h
    rw [abs_of_nonneg h.1]; exact h.2
  · have hl1 := ThmD.tendsto_lam1 (P := P) hlam0
    simp only [kfun]
    exact (tendsto_const_nhds (x := (1:ℝ)).div hl1 hlam0.ne').add (hl1.div_const 3)

end Moments

/-! ## The multiplicity-aware theorems at fixed λ < 1, abstract zero configuration -/

section Abstract

private lemma mult_tail_setup (Z : ZeroConfig) (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1)
    {θ₀ : ℝ → ℝ} (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hθ : ∃ Cθ : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ Cθ * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ CII : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ CII * Real.sqrt T * l T)
    (hoTl : ∀ f : ℝ → ℝ, f =o[atTop] (fun T => T * l T) →
      f =o[atTop] (fun T => (Z.N T (2 * T) : ℝ))) :
    (∀ᶠ T in atTop, 1 / 2 ≤ P.a T) ∧
    (∀ᶠ T in atTop, 0 ≤ θ₀ T / (P.a T * P.L T)) ∧
    Tendsto (fun T => θ₀ T / (P.a T * P.L T)) atTop (𝓝 0) ∧
    (fun T => (NII Z T : ℝ)) =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)) := by
  have hlam0 := hP.lam_pos
  have hlam1 : P.lam ≤ 1 := hlam.le
  obtain ⟨Cθ, hθ⟩ := hθ
  obtain ⟨CII, hII⟩ := hNII
  have hLtop := tendsto_L_atTop P hlam0
  have hapos : ∀ᶠ T in atTop, 1 / 2 ≤ P.a T := by
    filter_upwards [ha, hLtop.eventually_ge_atTop (4 * P.w)] with T h hL4
    have hw := hP.one_le_w; have hLpos : 0 < P.L T := by linarith
    have : 2 * P.w / P.L T ≤ 1 / 2 := by rw [div_le_iff₀ hLpos]; linarith
    linarith [h.1]
  have hB0 : ∀ᶠ T in atTop, 0 ≤ θ₀ T / (P.a T * P.L T) := by
    filter_upwards [hTail, hapos, eventually_l_pos] with T hTl ha2 hl
    have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
    exact div_nonneg hTl.theta_nonneg (by positivity)
  have hBto : Tendsto (fun T => θ₀ T / (P.a T * P.L T)) atTop (𝓝 0) := by
    have hup : Tendsto (fun T => 2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T)) atTop (𝓝 0) := by
      simpa using (tendsto_theta_over_L P hlam0 hlam1).const_mul (2 * |Cθ|)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup hB0 ?_
    filter_upwards [hTail, hapos, eventually_l_pos, hθ, eventually_gt_atTop (0:ℝ)]
      with T hTl ha2 hl hθT hT0
    have hLpos : 0 < P.L T := by simp only [Params.L]; positivity
    have hapos' : 0 < P.a T := by linarith
    have hq' : 0 ≤ l T * T ^ (P.lam / 2 - 1) / P.L T := by positivity
    rw [div_le_iff₀ (mul_pos hapos' hLpos)]
    calc θ₀ T ≤ Cθ * l T * T ^ (P.lam / 2 - 1) := hθT
      _ ≤ |Cθ| * l T * T ^ (P.lam / 2 - 1) := by gcongr; exact le_abs_self _
      _ = |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T) * P.L T := by field_simp
      _ ≤ (2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T)) * (P.a T * P.L T) := by
          have e : |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T) * P.L T
              = (2 * |Cθ| * (l T * T ^ (P.lam / 2 - 1) / P.L T)) * (1 / 2 * P.L T) := by ring
          rw [e]; gcongr
  exact ⟨hapos, hB0, hBto, isLittleO_NII_of Z ⟨CII, hII⟩ hoTl⟩

private lemma eventually_seamA_mult_of (Z : ZeroConfig) (P : Params) (hP : P.Valid)
    {θ₀ : ℝ → ℝ} (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hapos : ∀ᶠ T in atTop, 1 / 2 ≤ P.a T) {Q : ℝ → Prop}
    (hstep : ∀ T ≥ (0:ℝ), ZeroSide.PhiHatConj T P → ZeroSide.PhiHatReal T P →
      ZeroSide.PoissonSq T P → TailInputs Z P T (θ₀ T) → 0 < P.a T → 0 < P.L T → Q T) :
    ∀ᶠ T in atTop, Q T := by
  filter_upwards [hTail, (tendsto_L_atTop P hP.lam_pos).eventually_ge_atTop (8 * P.w),
    hapos, eventually_ge_atTop (0:ℝ), eventually_l_pos] with T hTl h8 ha2 hT0 hl
  have hlam0 := hP.lam_pos
  exact hstep T hT0 ZeroSide.phiHatConj ZeroSide.phiHatReal (ZeroSide.poissonSq hP h8) hTl
    (by linarith) (by simp only [Params.L]; positivity)

/-- Shared `c = 2` and `c = 3` multiplicity-aware bounds from abstract moment hypotheses. -/
theorem multBC_of_moments (Z : ZeroConfig) (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    (κ : ℝ) (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1)
    {θ₀ : ℝ → ℝ} (hTail : ∀ᶠ T in atTop, TailInputs Z P T (θ₀ T))
    (hθ : ∃ Cθ : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ Cθ * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ CII : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ CII * Real.sqrt T * l T)
    (hNtop : Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop)
    (hoTl : ∀ f : ℝ → ℝ, f =o[atTop] (fun T => T * l T) →
      f =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)))
    (htrace : ∀ δ > (0:ℝ), ∀ᶠ T in atTop, (1 - δ) * (Z.N T (2 * T) : ℝ) ≤ rtrace (P.hat T (Z.Gz P T)))
    (hfrob : ∀ δ > (0:ℝ), ∀ᶠ T in atTop, frobSq (P.hat T (Z.Gz P T)) ≤ (κ + δ) * (Z.N T (2 * T) : ℝ)) :
    DyadicLowerBound (2 - κ) (fun T => Z.N0s T (2 * T)) (fun T => Z.N T (2 * T)) ∧
    DyadicLowerBound (3 / 2 - κ / 2) (fun T => Z.Nd T (2 * T)) (fun T => Z.N T (2 * T)) := by
  obtain ⟨hapos, hB0, hBto, hNII_o⟩ := mult_tail_setup Z P hP hlam ha hTail hθ hNII hoTl
  refine ⟨?_, ?_⟩
  · simpa only [show (4 - 2 - κ) / 1 = 2 - κ by ring] using
      count_certificate_gen 4 2 3 4 1 (by norm_num) (by norm_num) Z P κ
        (fun T => (Z.N0s T (2 * T) : ℝ)) θ₀
        (eventually_seamA_mult_of Z P hP hTail hapos fun _ h0 hc hr hp htl ha' hL' => by
          simpa only [one_mul] using seamA_mult2 h0 hc hr hp htl ha' hL')
        hB0 hBto hNII_o hNtop htrace hfrob
  · simpa only [show (6 - 3 - κ) / 2 = 3 / 2 - κ / 2 by ring] using
      count_certificate_gen 6 3 5 6 2 (by norm_num) (by norm_num) Z P κ
        (fun T => (Z.Nd T (2 * T) : ℝ)) θ₀
        (eventually_seamA_mult_of Z P hP hTail hapos fun _ h0 hc hr hp htl ha' hL' =>
          seamA_mult3 h0 hc hr hp htl ha' hL')
        hB0 hBto hNII_o hNtop htrace hfrob

/-- **multiplicity-aware Theorems B and C at fixed λ ∈ (0,1)**:
`N₀ˢ(T,2T) ≥ (H(λ) − ε)·N(T,2T)` and `N_d(T,2T) ≥ (G(λ) − ε)·N(T,2T)`. -/
theorem thmBCmult_abstract (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) (hTr : ThmTracesHyp P Z) :
    DyadicLowerBound (Hfun P.lam) (fun T => Z.N0s T (2 * T)) (fun T => Z.N T (2 * T)) ∧
    DyadicLowerBound (Gfun P.lam) (fun T => Z.Nd T (2 * T)) (fun T => Z.N T (2 * T)) := by
  obtain ⟨hGzGp, ha, hNII, -⟩ := eventually_side_conditions Z H P hP
  obtain ⟨θ₀, hTail, Cθ, hθ⟩ := Tail.eventually_tailPackage Z H P hP
  obtain ⟨htrace, hfrob⟩ := moments_of_traces Z H P hP hlam hTr hGzGp ha
  simpa only [Hfun_eq_two_sub_kfun, Gfun] using multBC_of_moments Z P hP hlam (kfun P.lam) ha
    hTail ⟨Cθ, hθ⟩ hNII (tendsto_N_atTop Z H.RvM) (fun _ => isLittleO_N_of_isLittleO_Tl Z H.RvM)
    htrace hfrob

end Abstract

/-! ## ζ: fixed λ, then λ → 1⁻, then cumulative — NO hypotheses -/

section Zeta

private theorem thmBC_mult_lam {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    DyadicLowerBound (Hfun lam) (fun T => N0simple T (2 * T)) (fun T => Ncount T (2 * T)) ∧
    DyadicLowerBound (Gfun lam) (fun T => Ndist T (2 * T)) (fun T => Ncount T (2 * T)) := by
  have hP := paramsOf_valid taperProfile_stdProfile h0 h1.le
  exact thmBCmult_abstract zetaZeroConfig paperInputs_zeta (paramsOf stdProfile lam) hP h1
    (PrimeSide.thm_traces hP paperInputs_zeta)

/-- **At least 2/3 of the zeros of ζ are SIMPLE AND ON THE CRITICAL LINE, UNCONDITIONAL**
(this is the paper's [thm:B]): for every ε > 0 and all large T,
(2/3 − ε)·N(T,2T) ≤ N₀ˢ(T,2T), for Mathlib's riemannZeta. -/
theorem thmB₀_mult :
    DyadicLowerBound (2 / 3) (fun T => N0simple T (2 * T)) (fun T => Ncount T (2 * T)) :=
  eps_form_twoThirds (N := fun T => (Ncount T (2 * T) : ℝ))
    (lower := fun T => (N0simple T (2 * T) : ℝ)) (fun _ => Nat.cast_nonneg _)
    fun _ hl1 hl2 => (thmBC_mult_lam (by linarith) hl2).1

/-- **At least 5/6 of the zeros of ζ are DISTINCT, UNCONDITIONAL** (the paper's [thm:C]):
(5/6 − ε)·N(T,2T) ≤ N_d(T,2T). -/
theorem thmC₀_mult :
    DyadicLowerBound (5 / 6) (fun T => Ndist T (2 * T)) (fun T => Ncount T (2 * T)) :=
  eps_form_fiveSixths (N := fun T => (Ncount T (2 * T) : ℝ))
    (lower := fun T => (Ndist T (2 * T) : ℝ)) (fun _ => Nat.cast_nonneg _)
    fun _ hl1 hl2 => (thmBC_mult_lam (by linarith) hl2).2

/-- cumulative form: liminf N₀ˢ(T)/N(T) ≥ 2/3. -/
theorem thmB₀_mult_cumulative :
    DyadicLowerBound (2 / 3) (fun T => N0simple 0 T) (fun T => Ncount 0 T) :=
  cumulative_of_dyadic zetaSeam paperInputs_zeta.RvM (fun _ _ _ => N0simple_add' zetaSeam) thmB₀_mult

/-- cumulative form: liminf N_d(T)/N(T) ≥ 5/6. -/
theorem thmC₀_mult_cumulative :
    DyadicLowerBound (5 / 6) (fun T => Ndist 0 T) (fun T => Ncount 0 T) :=
  cumulative_of_dyadic zetaSeam paperInputs_zeta.RvM (fun _ _ _ => Ndist_add' zetaSeam) thmC₀_mult

end Zeta

end Zeta23

end
