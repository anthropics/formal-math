/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmD/Final.lean — **Theorem D** (the paper §8.1 [thm:D], the Montgomery–Taylor optimal
window), headline forms.

  thmD₀        : ∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, (HD 1 − ε) · N(T,2T) ≤ N₀*(T,2T)         — NO hypotheses,
  thmD₀_simple : … (2·c₁* − 1 − ε) · N(T,2T) ≤ N₀ˢ(T,2T),
  thmD₀_dist   : … (c₁* − ε) · N(T,2T) ≤ N_d(T,2T),
with c₁* = cStar 1 = √2 tan(1/√2)/(1 + tan(1/√2)/√2) [eq:vstar] and
HD 1 = 2 − 1/c₁* = 3/2 − cot(1/√2)/√2 (Zeta23.ThmD.HD_one); cumulative (liminf over (0,T]) forms;
and the fixed-λ forms at every λ ∈ (0,1) with constants HD λ = 2 − 1/c*(λ), 2c*(λ) − 1, c*(λ).
(Numerically 0.67250…, 0.50659…, 0.75329… — decimals are not formalized; the constants enter exactly.
The last two are the Cauchy–Schwarz forms; the paper's [thm:D] states the multiplicity-aware
constants 2 − 1/c₁* = 0.67250… for N₀ˢ and (3 − 1/c₁*)/2 = 0.83625… for N_d, proved in
Zeta23/ThmD/Mult.lean.)

Assembly: the D-prime side 'tracesBoundsD_concrete' (Zeta23/ThmD/Concrete.lean, from PaperInputs and
BridgeD's eventual LocalHypsCore for φ_D), the zero side for the window-realizing family 'P.atD T'
(Zeta23/ThmD/ZeroSideD.lean), the limit cRatio(λ₁; a_D, b_D, J_D) → c*(λ) (Zeta23/ThmD/Limit.lean), the
§6 endgame with abstract ratio constant (Zeta23/ThmD/Endgame.lean), then ζ: Z := zetaZeroConfig with
'paperInputs_zeta' (Zeta23/Final.lean: Weil EF, RvM, MV, Γ all proved), λ → 1⁻ (Limit.eps_form_*),
and dyadic summation (Main.cumulative_of_dyadic).
-/
import Zeta23.Final
import Zeta23.ThmD.Endgame
import Zeta23.ThmD.ZeroSideD
import Zeta23.ThmD.Limit

open Filter Topology

noncomputable section

namespace Zeta23
namespace ThmD

open Assembly

/-- Shared concrete-D inputs consumed by the §6 endgame abstracts. -/
abbrev ConcreteDSetup (Z : ZeroConfig) (P : Params) : Prop :=
  ConcreteDSetupG Z P P.lam1 (concreteDataD P Z).aT (concreteDataD P Z).bT
    (concreteDataD P Z).JT (concreteDataD P Z).trG (concreteDataD P Z).trG2

/-- Shared `ConcreteDSetupG` builder from `FactsDG`, `cRatio → c*`, local zero count, and trace
bridges (shared by `ζ` here and `L(s, χ)` in `ThmDE/Mult.lean`). -/
theorem concreteDSetupG_of (Z : ZeroConfig) (P : Params) (hP : P.Valid)
    {ell1f : ℝ → ℝ} {D : DataD P} (hFacts : FactsDG ell1f D)
    (hN : D.Ncnt = fun T => (Z.N T (2 * T) : ℝ))
    (ha : D.aT = fun T => (P.localFunD T).a)
    (hc : Tendsto (fun T => cRatio (P.L T / ell1f T) (D.aT T) (D.bT T) (D.JT T)) atTop (𝓝 (cStar P.lam)))
    (hloc : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (Z.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3))
    (hrt : ∀ᶠ T in atTop, RHLinalg.rtrace ((P.atD T).hat T (Z.Gz (P.atD T) T)) = (D.aT T * P.L T)⁻¹ * D.trG T)
    (hfr : ∀ᶠ T in atTop, RHLinalg.frobSq ((P.atD T).hat T (Z.Gz (P.atD T) T)) = ((D.aT T * P.L T)⁻¹) ^ 2 * D.trG2 T) :
    ConcreteDSetupG Z P (fun T => P.L T / ell1f T) D.aT D.bT D.JT D.trG D.trG2 := by
  obtain ⟨A₀, hA₀, hloc'⟩ := hloc
  exact {
    hTr := hN ▸ tracesBoundsDG_of_factsDG _ hFacts
    hc := hc
    hc0 := cStar_pos hP.lam_pos hP.lam_le_one
    ha := hFacts.ab_range.mono fun _ h => ⟨h.1.trans h.2.1, h.2.2.1⟩
    hBlock := eventually_blockInputsD Z hP
    hTailPack := eventually_tailPackageD_of_localCount Z hP hA₀ hloc'
    hNII := Tail.eventually_NII_le Z hA₀ hloc'
    hrt := hrt
    hfr := hfr
    hida := Eventually.of_forall fun T => by rw [ha]; exact Params.atD_a T hP
    hcalE := calE_tendsto_zero P hP.lam_pos hP.lam_le_one (zero_le_one.trans hP.one_le_w)
  }

/-- Build the shared concrete-D endgame pack from `PaperInputs` + `P.Valid`. -/
theorem concreteDSetup (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid) :
    ConcreteDSetup Z P := by
  have hGzGp := eventually_GzGpD Z H hP
  exact concreteDSetupG_of Z P hP (concreteFactsD hP H (localHypsCoreD_eventually hP))
    rfl rfl (tendsto_cRatio_concrete hP Z) H.RvM.local_count
    (hGzGp.mono fun T hGG => by
      rw [rtrace_hat, hGG, rtrace_tilde_Gp, Params.atD_trGtilde T hP, Params.atD_a T hP]; rfl)
    (hGzGp.mono fun T hGG => by
      rw [frobSq_hat, hGG, frobSq_tilde_Gp, Params.atD_trGtildeSq T hP, Params.atD_a T hP]; rfl)

/-- **Theorem D at fixed λ ∈ (0,1), abstract zero configuration with the paper's inputs**,
constant `HD λ = 2 − 1/c*(λ)`. -/
theorem thmD_lam_abstract (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) :
    DyadicLowerBound (HD P.lam) (fun T => Z.N0star T (2 * T)) (fun T => Z.N T (2 * T)) := by
  simpa only [HD, one_div] using (concreteDSetup Z H P hP).thmD_lam hP hlam
    (tendsto_N_atTop Z H.RvM) (fun _ h => isLittleO_N_of_isLittleO_Tl Z H.RvM h)

/-! ## ζ: fixed λ, then λ → 1⁻, then cumulative — NO hypotheses -/

section Zeta

/-- **Theorem D at fixed λ ∈ (0,1)**, Thm-A line, UNCONDITIONAL:
N₀*(T,2T) ≥ (2 − 1/c*(λ) − ε) N(T,2T) for all large T. -/
theorem thmD_lam {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    DyadicLowerBound (HD lam) (fun T => N0star T (2 * T)) (fun T => Ncount T (2 * T)) := by
  have hP := paramsOf_valid taperProfile_stdProfile h0 h1.le
  exact thmD_lam_abstract zetaZeroConfig paperInputs_zeta (paramsOf stdProfile lam) hP h1

/-- **Theorem D** [thm:D], UNCONDITIONAL: for every ε > 0 and all large T,
N₀*(T,2T) ≥ (2 − 1/c₁* − ε) N(T,2T), where 2 − 1/c₁* = HD 1 = 3/2 − cot(1/√2)/√2 (= 0.6725…). -/
theorem thmD₀ :
    DyadicLowerBound (HD 1) (fun T => N0star T (2 * T)) (fun T => Ncount T (2 * T)) :=
  dyadic_of_eps_form eps_form_HD fun _ h0 h1 => thmD_lam h0 h1

end Zeta

end ThmD
end Zeta23

end
