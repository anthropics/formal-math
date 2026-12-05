/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmD/Mult.lean — the multiplicity-aware Theorem D, i.e. the second and third constants of the
paper's [thm:D]: with the Montgomery–Taylor window, at least 2 − 1/c₁* = 0.67250… of the zeros are
SIMPLE AND on the critical line, and at least (3 − 1/c₁*)/2 = 0.83625… are DISTINCT (the
Cauchy–Schwarz forms in Zeta23/ThmD/Final.lean give 2c₁* − 1 = 0.50659… and c₁* = 0.75329…) — by
running the c = 2 / c = 3 rank–trace inequalities (Assembly/SeamMult.lean; the zero side uses only
the Poisson identity, so the window-realizing family P.atD plugs in) through the Theorem-D endgame.
For Mathlib's riemannZeta, NO hypotheses.  The multiplicity-aware zero side and seams are
ZeroSide/Mult.lean and Assembly/SeamMult.lean; the underlying bookkeeping is Σ_ρ (c·m_ρ − m_ρ²).
-/
import Zeta23.ThmD.Final
import Zeta23.FinalMult

noncomputable section

open Filter Asymptotics Topology Real RHLinalg

namespace Zeta23
namespace ThmD

open Assembly

section Abstract

/-- Shared Seam-A transfer on `P.atD T`, reused by zeta (`ThmD`) and Dirichlet (`ThmDE`). -/
theorem eventually_atD_of_seamA (Z : ZeroConfig) (P : Params) (hP : P.Valid)
    {aT trG trG2 θ₀ : ℝ → ℝ}
    (ha : ∀ᶠ T in atTop, 1 / 2 ≤ aT T ∧ aT T ≤ 1)
    (hTail : ∀ᶠ T in atTop, TailInputs Z (P.atD T) T (θ₀ T))
    (hrt : ∀ᶠ T in atTop, rtrace ((P.atD T).hat T (Z.Gz (P.atD T) T)) = (aT T * P.L T)⁻¹ * trG T)
    (hfr : ∀ᶠ T in atTop, frobSq ((P.atD T).hat T (Z.Gz (P.atD T) T)) = ((aT T * P.L T)⁻¹) ^ 2 * trG2 T)
    (hida : ∀ᶠ T in atTop, (P.atD T).a T = aT T)
    {c kN kNII : ℝ} {rhs : ℝ → ℝ}
    (hseam : ∀ T ≥ (0:ℝ), ZeroSide.PhiHatConj T (P.atD T) → ZeroSide.PhiHatReal T (P.atD T) →
      ZeroSide.PoissonSq T (P.atD T) → TailInputs Z (P.atD T) T (θ₀ T) →
      0 < (P.atD T).a T → 0 < (P.atD T).L T →
      c * rtrace ((P.atD T).hat T (Z.Gz (P.atD T) T)) - frobSq ((P.atD T).hat T (Z.Gz (P.atD T) T))
        - kN * (Z.N T (2 * T) : ℝ) - kNII * (NII Z T : ℝ)
        - θ₀ T / ((P.atD T).a T * (P.atD T).L T) *
            (c + 2 * Real.sqrt (frobSq ((P.atD T).hat T (Z.Gz (P.atD T) T)))
              + θ₀ T / ((P.atD T).a T * (P.atD T).L T))
        ≤ rhs T) :
    ∀ᶠ T in atTop,
      c * ((aT T * P.L T)⁻¹ * trG T) - ((aT T * P.L T)⁻¹) ^ 2 * trG2 T
        - kN * (Z.N T (2 * T) : ℝ) - kNII * (NII Z T : ℝ)
        - θ₀ T / (aT T * P.L T) *
            (c + 2 * Real.sqrt (((aT T * P.L T)⁻¹) ^ 2 * trG2 T) + θ₀ T / (aT T * P.L T))
        ≤ rhs T :=
  eventually_atD_of_seam Z P hP ha hrt hfr hida
    (hTail.and (eventually_w8 hP) |>.mono fun T ⟨hTl, h8⟩ hT0 ha' hL' =>
      hseam T hT0 (fun z => GzGp.phiHat_conj _ T z) (fun r => GzGp.phiHat_ofReal _ T r)
        (poissonSqD hP h8) hTl ha' hL')

/-- Unified `c = 2` and `c = 3` multiplicity-aware Theorem-D endgame on `P.atD T`,
shared by `ζ` (`ThmD`) and `L(s, χ)` (`ThmDE`). -/
theorem thmD_mult_pair_of_atD (Z : ZeroConfig) (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    {aT cT trG trG2 θ₀ : ℝ → ℝ}
    (hTr1 : EvBound (fun T => trG T - aT T * P.L T * (Z.N T (2 * T) : ℝ))
      (fun T => P.L T * Real.sqrt (P.X T)))
    (hFr2 : EvBound (fun T => max (trG2 T / (aT T * P.L T) ^ 2 - (cT T)⁻¹ * (Z.N T (2 * T) : ℝ)) 0)
      (fun T => P.calE T * ((cT T)⁻¹ * (Z.N T (2 * T) : ℝ))))
    {c : ℝ} (hc0 : 0 < c) (hc : Tendsto cT atTop (𝓝 c))
    (ha : ∀ᶠ T in atTop, 1 / 2 ≤ aT T ∧ aT T ≤ 1)
    (hTail : ∀ᶠ T in atTop, TailInputs Z (P.atD T) T (θ₀ T))
    (hθ₀ : ∃ C : ℝ, ∀ᶠ T in atTop, θ₀ T ≤ C * l T * T ^ (P.lam / 2 - 1))
    (hNII : ∃ C : ℝ, ∀ᶠ T in atTop, (NII Z T : ℝ) ≤ C * Real.sqrt T * l T)
    (hNtop : Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop)
    (hoTl : ∀ f : ℝ → ℝ, f =o[atTop] (fun T => T * l T) → f =o[atTop] (fun T => (Z.N T (2 * T) : ℝ)))
    (hrt : ∀ᶠ T in atTop, rtrace ((P.atD T).hat T (Z.Gz (P.atD T) T)) = (aT T * P.L T)⁻¹ * trG T)
    (hfr : ∀ᶠ T in atTop, frobSq ((P.atD T).hat T (Z.Gz (P.atD T) T)) = ((aT T * P.L T)⁻¹) ^ 2 * trG2 T)
    (hida : ∀ᶠ T in atTop, (P.atD T).a T = aT T)
    (hcalE : Tendsto P.calE atTop (𝓝 0)) :
    DyadicLowerBound (2 - c⁻¹) (fun T => Z.N0s T (2 * T)) (fun T => Z.N T (2 * T)) ∧
    DyadicLowerBound (3 / 2 - c⁻¹ / 2) (fun T => Z.Nd T (2 * T)) (fun T => Z.N T (2 * T)) := by
  have hθ0 : ∀ᶠ T in atTop, 0 ≤ θ₀ T := hTail.mono fun _ h => h.theta_nonneg
  refine ⟨?_, ?_⟩
  · simpa only [show (4 - 2 - c⁻¹) / 1 = 2 - c⁻¹ by ring] using
      thmD_moment_core 4 2 3 4 1 (by norm_num) (by norm_num) Z P hP hlam hTr1 hFr2 hc0 hc ha
        hθ0 hθ₀ hNII hNtop hoTl hcalE
        (eventually_atD_of_seamA Z P hP ha hTail hrt hfr hida
          (fun _ h0 hc' hr hp htl ha' hL' => by
            simpa only [one_mul] using seamA_mult2 h0 hc' hr hp htl ha' hL'))
  · simpa only [show (6 - 3 - c⁻¹) / 2 = 3 / 2 - c⁻¹ / 2 by ring] using
      thmD_moment_core 6 3 5 6 2 (by norm_num) (by norm_num) Z P hP hlam hTr1 hFr2 hc0 hc ha
        hθ0 hθ₀ hNII hNtop hoTl hcalE
        (eventually_atD_of_seamA Z P hP ha hTail hrt hfr hida
          (fun _ h0 hc' hr hp htl ha' hL' => seamA_mult3 h0 hc' hr hp htl ha' hL'))

end Abstract

/-! ## fixed λ, abstract Z with the paper's inputs; then ζ; then λ → 1⁻ -/

/-- GD(λ) := 3/2 − 1/(2c*(λ)) = (HD(λ) + 1)/2;  GD(1) = 0.83625… -/
def GD (lam : ℝ) : ℝ := 3 / 2 - (cStar lam)⁻¹ / 2

lemma GD_eq (lam : ℝ) : GD lam = (HD lam + 1) / 2 := by simp only [GD, HD, one_div]; ring

/-- The `GD`-rate `λ → 1⁻` step (via `GD = (HD + 1) / 2`), shared by `ζ` and `L(s, χ)`. -/
theorem eps_form_GD {N lower : ℝ → ℝ} (hN : ∀ T, 0 ≤ N T)
    (h : ∀ lam : ℝ, 1 / 2 ≤ lam → lam < 1 → EpsLowerBound (GD lam) lower N) :
    EpsLowerBound (GD 1) lower N := by
  have hHD := eps_form_HD (N := N) (lower := fun T => 2 * lower T - N T) hN
    (fun lam hl1 hl2 ε hε => by
      obtain ⟨T₀, hT₀⟩ := h lam hl1 hl2 (ε / 2) (by linarith)
      refine ⟨T₀, fun T hT => ?_⟩
      have := hT₀ T hT; simp only [GD_eq] at this; linarith)
  intro ε hε
  obtain ⟨T₀, hT₀⟩ := hHD (2 * ε) (by linarith)
  refine ⟨T₀, fun T hT => ?_⟩
  have := hT₀ T hT; rw [GD_eq]; linarith

/-- Both multiplicity-aware Theorem-D bounds from `ConcreteDSetupG`, shared by `ζ` and `L(s, χ)`. -/
theorem ConcreteDSetupG.thmD_mult_pair {Z : ZeroConfig} {P : Params}
    {lam1f aT bT JT trG trG2 : ℝ → ℝ} (S : ConcreteDSetupG Z P lam1f aT bT JT trG trG2)
    (hP : P.Valid) (hlam : P.lam < 1)
    (hNtop : Tendsto (fun T => (Z.N T (2 * T) : ℝ)) atTop atTop)
    (hoTl : ∀ f : ℝ → ℝ, f =o[atTop] (fun T => T * l T) →
      f =o[atTop] (fun T => (Z.N T (2 * T) : ℝ))) :
    DyadicLowerBound (HD P.lam) (fun T => Z.N0s T (2 * T)) (fun T => Z.N T (2 * T)) ∧
    DyadicLowerBound (GD P.lam) (fun T => Z.Nd T (2 * T)) (fun T => Z.N T (2 * T)) := by
  obtain ⟨θ₀, hTail, hθ₀⟩ := S.hTailPack
  simpa only [HD, GD, one_div] using
    thmD_mult_pair_of_atD Z P hP hlam S.hTr.tr1 S.hTr.frhat S.hc0 S.hc S.ha hTail hθ₀ S.hNII
      hNtop hoTl S.hrt S.hfr S.hida S.hcalE

/-- both lines at fixed λ ∈ (0,1), abstract zero configuration. -/
theorem thmD_mult_lam_abstract (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) :
    DyadicLowerBound (HD P.lam) (fun T => Z.N0s T (2 * T)) (fun T => Z.N T (2 * T)) ∧
    DyadicLowerBound (GD P.lam) (fun T => Z.Nd T (2 * T)) (fun T => Z.N T (2 * T)) :=
  (concreteDSetup Z H P hP).thmD_mult_pair hP hlam (tendsto_N_atTop Z H.RvM)
    (fun _ h => isLittleO_N_of_isLittleO_Tl Z H.RvM h)

private theorem thmD_mult_lam {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    DyadicLowerBound (HD lam) (fun T => N0simple T (2 * T)) (fun T => Ncount T (2 * T)) ∧
    DyadicLowerBound (GD lam) (fun T => Ndist T (2 * T)) (fun T => Ncount T (2 * T)) := by
  have hP := paramsOf_valid taperProfile_stdProfile h0 h1.le
  simpa [paramsOf] using thmD_mult_lam_abstract zetaZeroConfig paperInputs_zeta
    (paramsOf stdProfile lam) hP h1

/-- **0.6725… of the zeros of ζ are SIMPLE AND ON THE CRITICAL LINE, UNCONDITIONAL**
([thm:D]'s second constant: `HD 1 = 2 − 1/c₁*`). -/
theorem thmD₀_simple_mult :
    DyadicLowerBound (HD 1) (fun T => N0simple T (2 * T)) (fun T => Ncount T (2 * T)) :=
  eps_form_HD (N := fun T => (Ncount T (2 * T) : ℝ)) (lower := fun T => (N0simple T (2 * T) : ℝ))
    (fun _ => Nat.cast_nonneg _) fun _ hl1 hl2 => (thmD_mult_lam (by linarith) hl2).1

/-- **(3 − 1/c₁*)/2 = 0.83625… of the zeros of ζ are DISTINCT, UNCONDITIONAL** ([thm:D]'s third
constant). -/
theorem thmD₀_dist_mult :
    DyadicLowerBound (GD 1) (fun T => Ndist T (2 * T)) (fun T => Ncount T (2 * T)) :=
  eps_form_GD (N := fun T => (Ncount T (2 * T) : ℝ)) (lower := fun T => (Ndist T (2 * T) : ℝ))
    (fun _ => Nat.cast_nonneg _) fun _ hl1 hl2 => (thmD_mult_lam (by linarith) hl2).2

/-- cumulative: liminf N₀ˢ(T)/N(T) ≥ 0.6725… -/
theorem thmD₀_simple_mult_cumulative :
    DyadicLowerBound (HD 1) (fun T => N0simple 0 T) (fun T => Ncount 0 T) :=
  cumulative_of_dyadic zetaSeam paperInputs_zeta.RvM (fun _ _ _ => N0simple_add' zetaSeam)
    thmD₀_simple_mult

/-- cumulative: liminf N_d(T)/N(T) ≥ 0.83625… -/
theorem thmD₀_dist_mult_cumulative :
    DyadicLowerBound (GD 1) (fun T => Ndist 0 T) (fun T => Ncount 0 T) :=
  cumulative_of_dyadic zetaSeam paperInputs_zeta.RvM (fun _ _ _ => Ndist_add' zetaSeam)
    thmD₀_dist_mult

end ThmD
end Zeta23

end
