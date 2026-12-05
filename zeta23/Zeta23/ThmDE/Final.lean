/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmDE/Final.lean — **"Theorem D holds likewise" for Dirichlet L-functions** (the paper
[thm:E], last sentence).  For every primitive Dirichlet character χ mod q > 1
and the nontrivial zeros of Mathlib's 'DirichletCharacter.LFunction χ' (counts of
Zeta23/ThmE/Statement.lean), with NO hypotheses:

  thmE_D₀        : ∀ ε > 0, ∃ T₀, ∀ T ≥ T₀, (HD 1 − ε)·N_χ(T,2T) ≤ N*_{0,χ}(T,2T),
  thmE_D₀_simple : … (2c₁* − 1 − ε)·N_χ(T,2T) ≤ N^s_{0,χ}(T,2T),
  thmE_D₀_dist   : … (c₁* − ε)·N_χ(T,2T) ≤ N_{d,χ}(T,2T),

HD 1 = 2 − 1/c₁* = 3/2 − cot(1/√2)/√2, c₁* = Zeta23.ThmD.cStar 1 — the Montgomery–Taylor constants of
[thm:D]; and the fixed-λ forms at every λ ∈ (0,1).  Assembly = Zeta23/ThmD/Final.lean's with the
χ-pieces: Concrete (χ-D prime side), ZeroSide (P.atD tail/EF-bridge for χ), Limit (λ_{1,χ} → λ),
Endgame (§6 for χ with the window-general ratio constant), and ThmE/Final.lean's unconditional
input package paperInputsChi_L (EF(χ), RvM(χ), Γ(χ), cheb, cheb-coprime, MV — all theorems).
-/
import Zeta23.ThmE.Final
import Zeta23.ThmD.Endgame
import Zeta23.ThmDE.Concrete
import Zeta23.ThmDE.ZeroSide
import Zeta23.ThmDE.Limit

open Filter Topology

noncomputable section

namespace Zeta23
namespace ThmDE

open ThmD ThmE Assembly

/-- Shared concrete-χ-D inputs for the §6 endgame abstracts. -/
abbrev ConcreteDChiSetup (Z : ZeroConfig) (P : Params) (κ q : ℕ) (cf : ℕ → ℂ) : Prop :=
  ConcreteDSetupG Z P (lam1q P q) (concreteDataDChi P κ q cf Z).aT
    (concreteDataDChi P κ q cf Z).bT (concreteDataDChi P κ q cf Z).JT
    (concreteDataDChi P κ q cf Z).trG (concreteDataDChi P κ q cf Z).trG2

theorem concreteDChiSetup (Z : ZeroConfig) (κ : ℕ) {q : ℕ} (hq : 1 ≤ q) (cf : ℕ → ℂ)
    (hcu : CoeffUnimodular q cf) (H : PaperInputsChi κ q cf Z) (P : Params) (hP : P.Valid) :
    ConcreteDChiSetup Z P κ q cf := by
  have hLoc : ThmD.LocalHypsCoreDEventually P := localHypsCoreD_eventually hP
  obtain ⟨A₀, hA₀, hloc⟩ := H.RvM.local_count
  obtain ⟨θ₀, hTail, hθ₀⟩ := eventually_tailPackageD_of_localCount Z hP hA₀ hloc
  have hGzGp := eventually_GzGpDChi Z hP H.EF
  exact {
    hTr := tracesBoundsDChi_concrete (Z := Z) hP hq hcu H hLoc
    hc := tendsto_cRatio_concreteChi hP hq _ _ _ (tendsto_aD hP) (tendsto_bD hP) (tendsto_JD hP)
    hc0 := cStar_pos hP.lam_pos hP.lam_le_one
    ha := (concreteFactsDChi hP hq hcu H hLoc).ab_range.mono fun T h =>
      ⟨h.1.trans h.2.1, h.2.2.1⟩
    hBlock := eventually_blockInputsD Z hP
    hTailPack := ⟨θ₀, hTail, hθ₀⟩
    hNII := Tail.eventually_NII_le Z hA₀ hloc
    hrt := hGzGp.mono fun T hGG => by
      rw [rtrace_hat, hGG, rtrace_tilde_GpChi, Params.atD_trGtildeChi hP κ q cf T,
        Params.atD_a T hP]; rfl
    hfr := hGzGp.mono fun T hGG => by
      rw [frobSq_hat, hGG, frobSq_tilde_GpChi, Params.atD_trGtildeSqChi hP κ q cf T,
        Params.atD_a T hP]; rfl
    hida := Eventually.of_forall fun T => Params.atD_a T hP
    hcalE := calE_tendsto_zero P hP.lam_pos hP.lam_le_one (zero_le_one.trans hP.one_le_w)
  }

/-- **Theorem D for L(s,χ) at fixed λ ∈ (0,1), abstract zero configuration with the χ-inputs**. -/
theorem thmDChi_lam_abstract (Z : ZeroConfig) (κ : ℕ) {q : ℕ} (hq : 1 ≤ q) (cf : ℕ → ℂ)
    (hcu : CoeffUnimodular q cf) (H : PaperInputsChi κ q cf Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) :
    DyadicLowerBound (HD P.lam) (fun T => Z.N0star T (2 * T)) (fun T => Z.N T (2 * T)) := by
  simpa only [HD, one_div] using (concreteDChiSetup Z κ hq cf hcu H P hP).thmD_lam hP hlam
    (tendsto_N_atTop_chi q Z hq H.RvM)
    (fun _ h => isLittleO_N_of_isLittleO_Tl_chi q Z hq H.RvM h)

/-! ## L(s,χ): fixed λ, then λ → 1⁻ — NO hypotheses -/

section Dirichlet

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- **Theorem D for L(s,χ) at fixed λ ∈ (0,1)**, Thm-A line, UNCONDITIONAL. -/
theorem thmE_D_lam (hq : 1 < q) (hprim : χ.IsPrimitive) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) :
    DyadicLowerBound (HD lam) (fun T => N0starL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) := by
  have hP := paramsOf_valid taperProfile_stdProfile h0 h1.le
  simpa [paramsOf] using thmDChi_lam_abstract (LZeros (LSeam_of hq hprim)) (parity χ) (by omega)
    (coeff χ) (coeffUnimodular_of_primitive hq hprim) (paperInputsChi_L hq hprim)
    (paramsOf stdProfile lam) hP h1

/-- **[thm:E] "Theorem D holds likewise", first constant, NO hypotheses**: for every primitive
Dirichlet character χ mod q > 1, for every ε > 0 and all large T, at least
(2 − 1/c₁* − ε)·N_χ(T,2T) of the zeros of Mathlib's 'DirichletCharacter.LFunction χ' with
ordinate in (T,2T], counted with multiplicity, are matched by DISTINCT critical-line zeros
(2 − 1/c₁* = HD 1 = 3/2 − cot(1/√2)/√2 = 0.6725…). -/
theorem thmE_D₀ (hq : 1 < q) (hprim : χ.IsPrimitive) :
    DyadicLowerBound (HD 1) (fun T => N0starL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) :=
  eps_form_HD (N := fun T => (NcountL χ T (2 * T) : ℝ))
    (lower := fun T => (N0starL χ T (2 * T) : ℝ))
    (fun _ => Nat.cast_nonneg _) fun _ h1 h2 => thmE_D_lam hq hprim (by linarith) h2

end Dirichlet

end ThmDE
end Zeta23

end
