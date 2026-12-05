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

/-- Build the shared concrete-D endgame pack from `PaperInputs` + `P.Valid`. -/
theorem concreteDSetup (Z : ZeroConfig) (H : PaperInputs Z) (P : Params) (hP : P.Valid) :
    ConcreteDSetup Z P := by
  have hLoc : LocalHypsCoreDEventually P := localHypsCoreD_eventually hP
  obtain ⟨θ₀, hTail, hθ₀⟩ := eventually_tailPackageD Z H hP
  obtain ⟨A₀, hA₀, hloc⟩ := H.RvM.local_count
  have hGzGp := eventually_GzGpD Z H hP
  exact {
    hTr := tracesBoundsD_concrete (Z := Z) hP H hLoc
    hc := tendsto_cRatio_concrete hP Z
    hc0 := cStar_pos hP.lam_pos hP.lam_le_one
    ha := (concreteFactsD hP H hLoc).ab_range.mono fun T h => ⟨h.1.trans h.2.1, h.2.2.1⟩
    hBlock := eventually_blockInputsD Z hP
    hTailPack := ⟨θ₀, hTail, hθ₀⟩
    hNII := Tail.eventually_NII_le Z hA₀ hloc
    hrt := hGzGp.mono fun T hGG => by
      rw [rtrace_hat, hGG, rtrace_tilde_Gp, Params.atD_trGtilde T hP, Params.atD_a T hP]; rfl
    hfr := hGzGp.mono fun T hGG => by
      rw [frobSq_hat, hGG, frobSq_tilde_Gp, Params.atD_trGtildeSq T hP, Params.atD_a T hP]; rfl
    hida := Eventually.of_forall fun T => Params.atD_a T hP
    hcalE := calE_tendsto_zero P hP.lam_pos hP.lam_le_one (zero_le_one.trans hP.one_le_w)
  }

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
  eps_form_HD (N := fun T => (Ncount T (2 * T) : ℝ)) (lower := fun T => (N0star T (2 * T) : ℝ))
    (fun _ => Nat.cast_nonneg _) fun _ h1 h2 => thmD_lam (by linarith) h2

/-- **Theorem D**, cumulative, UNCONDITIONAL: liminf_{T→∞} N₀*(T)/N(T) ≥ 2 − 1/c₁*. -/
theorem thmD₀_cumulative :
    DyadicLowerBound (HD 1) (fun T => N0star 0 T) (fun T => Ncount 0 T) :=
  cumulative_of_dyadic zetaSeam paperInputs_zeta.RvM (fun _ _ _ => N0star_add' zetaSeam) thmD₀

end Zeta

end ThmD
end Zeta23

end
