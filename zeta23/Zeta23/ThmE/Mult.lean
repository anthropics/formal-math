/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/Mult.lean — the multiplicity-aware Theorem E ([thm:E] with the paper's stated constants):
for every primitive Dirichlet character χ mod q > 1 and Mathlib's 'DirichletCharacter.LFunction χ',
NO hypotheses: at least (2/3 − ε)·N_χ(T,2T) of the zeros are SIMPLE AND on the critical line and at
least (5/6 − ε)·N_χ(T,2T) are DISTINCT (the Cauchy–Schwarz forms in Zeta23/ThmE/Final.lean give 1/2
and 3/4); fixed-λ forms with H(λ), G(λ).  This is Zeta23/FinalMult.lean's moments/certificate
argument with the χ-scalars (ℓ_{1,χ}, λ_{1,χ}, ν_{X,χ}) of Zeta23/ThmE/AssemblyQ.lean.  The
multiplicity-aware zero side, seams and certificates are ZeroSide/Mult.lean, Assembly/SeamMult.lean
and Assembly/Certificate*.lean.
-/
import Zeta23.FinalMult
import Zeta23.ThmE.Final
import Zeta23.ThmDE.Limit

noncomputable section

open Filter Asymptotics Topology Real RHLinalg

namespace Zeta23
namespace ThmE

open Assembly

section Moments

variable (Z : ZeroConfig) (κ : ℕ) {q : ℕ} (hq : 1 ≤ q) (cf : ℕ → ℂ) (hRvM : RiemannVonMangoldtChi q Z) (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
  (hTr : ThmTracesHypChi P κ q cf Z)
  (hGzGp : ∀ᶠ T in atTop, Z.Gz P T = GpChi P κ q cf T)
  (ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1)

include hq hRvM hP hlam hTr hGzGp ha in
/-- [thm:traces] + H-RvM ⟹ the two moment hypotheses of the certificate with κ = κ(λ):
tr Ĝ ≥ (1 − δ)N and ‖Ĝ‖_F² ≤ (κ(λ) + δ)N eventually, for every δ > 0. -/
theorem moments_of_traces_chi :
    (∀ δ > (0:ℝ), ∀ᶠ T in atTop, (1 - δ) * (Z.N T (2 * T) : ℝ) ≤ rtrace (P.hat T (Z.Gz P T))) ∧
    (∀ δ > (0:ℝ), ∀ᶠ T in atTop,
      frobSq (P.hat T (Z.Gz P T)) ≤ (kfun P.lam + δ) * (Z.N T (2 * T) : ℝ)) := by
  have hlam0 := hP.lam_pos
  refine moments_of_traces_core Z P hP hlam ha (lam1q P q) (ell1q q)
    (trGtildeChi P κ q cf) (trGtildeSqChi P κ q cf) (mainTr2Chi P q)
    hTr.tr1 hTr.tr2 hRvM.main
    ((eventually_gt_atTop (0:ℝ)).and eventually_l_pos |>.mono fun _ ⟨h0, hl⟩ => ell1q_pos hq h0 hl)
    (hGzGp.mono fun T hGG _ _ _ ha0 hL0 hl0 h1 hcE h2 h3 => by
      have hSB := seamBChi P κ q cf hGG ha0 hL0 hl0 h1 hcE h2 h3; exact ⟨hSB.1, by linarith [hSB.2]⟩)
    ?_ ?_ (tendsto_N_atTop_chi q Z hq hRvM) (fun _ => isLittleO_N_of_isLittleO_Tl_chi q Z hq hRvM)
  · refine isBigO_one_of_abs_le (C := 2 / P.lam + 1 / 3) ?_
    filter_upwards [eventually_clam_bounds_chi q P hq hlam0 hlam.le] with T h
    rw [abs_of_nonneg h.1]; exact h.2
  · have hl1 := ThmDE.tendsto_lam1q (P := P) hP hq
    simp only [kfun]
    exact (tendsto_const_nhds (x := (1:ℝ)).div hl1 hlam0.ne').add (hl1.div_const 3)

end Moments

section Abstract

/-- **multiplicity-aware Theorems B and C at fixed λ ∈ (0,1)** for a χ-configuration. -/
theorem thmBCmult_chi_abstract (Z : ZeroConfig) (κ : ℕ) {q : ℕ} (hq : 1 ≤ q) (cf : ℕ → ℂ)
    (hRvM : RiemannVonMangoldtChi q Z) (P : Params) (hP : P.Valid) (hlam : P.lam < 1)
    (hTr : ThmTracesHypChi P κ q cf Z)
    (hGzGp : ∀ᶠ T in atTop, Z.Gz P T = GpChi P κ q cf T) :
    DyadicLowerBound (Hfun P.lam) (fun T => Z.N0s T (2 * T)) (fun T => Z.N T (2 * T)) ∧
    DyadicLowerBound (Gfun P.lam) (fun T => Z.Nd T (2 * T)) (fun T => Z.N T (2 * T)) := by
  obtain ⟨θ₀, hTail, Cθ, hθ⟩ := tailPackageChi Z hRvM P hP
  have ha : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ P.a T ∧ P.a T ≤ 1 := by
    filter_upwards [(Tail.tendsto_L_atTop _ hP).eventually_ge_atTop (8 * P.w)] with T hwL
    exact ⟨(Params.one_sub_le_b hP hwL).trans (Params.b_le_a hP hwL), Params.a_le_one hP hwL⟩
  obtain ⟨htrace, hfrob⟩ := moments_of_traces_chi Z κ hq cf hRvM P hP hlam hTr hGzGp ha
  simpa only [Hfun_eq_two_sub_kfun, Gfun] using multBC_of_moments Z P hP hlam (kfun P.lam) ha
    hTail ⟨Cθ, hθ⟩ (NIIChi Z hRvM) (tendsto_N_atTop_chi q Z hq hRvM)
    (fun _ => isLittleO_N_of_isLittleO_Tl_chi q Z hq hRvM) htrace hfrob

end Abstract

/-! ## L(s,χ): fixed λ, then λ → 1⁻ — NO hypotheses -/

section Dirichlet

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem thmE_BC_mult_lam (hq : 1 < q) (hprim : χ.IsPrimitive) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) :
    DyadicLowerBound (Hfun lam) (fun T => N0simpleL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) ∧
    DyadicLowerBound (Gfun lam) (fun T => NdistL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) := by
  have hP := paramsOf_valid taperProfile_stdProfile h0 h1.le
  have H := paperInputsChi_L hq hprim
  have hTr := thm_traces_chi hP (by omega) (coeffUnimodular_of_primitive hq hprim) H
    (PrimeSide.localHypsEventually hP)
  have hGzGp := eventually_GzGpChi _ hP H.EF
  simpa [paramsOf] using thmBCmult_chi_abstract (LZeros (LSeam_of hq hprim)) (parity χ) (by omega)
    (coeff χ) H.RvM (paramsOf stdProfile lam) hP h1 hTr hGzGp

/-- **At least 2/3 of the zeros of L(s,χ) are SIMPLE AND ON THE CRITICAL LINE, UNCONDITIONAL**
(every primitive χ mod q > 1; as stated in [thm:E]). -/
theorem thmE_B₀_mult (hq : 1 < q) (hprim : χ.IsPrimitive) :
    DyadicLowerBound (2 / 3) (fun T => N0simpleL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) :=
  eps_form_twoThirds (N := fun T => (NcountL χ T (2 * T) : ℝ))
    (lower := fun T => (N0simpleL χ T (2 * T) : ℝ)) (fun _ => Nat.cast_nonneg _)
    fun _ hl1 hl2 => (thmE_BC_mult_lam hq hprim (by linarith) hl2).1

/-- **At least 5/6 of the zeros of L(s,χ) are DISTINCT, UNCONDITIONAL** (every primitive χ mod
q > 1; as stated in [thm:E]). -/
theorem thmE_C₀_mult (hq : 1 < q) (hprim : χ.IsPrimitive) :
    DyadicLowerBound (5 / 6) (fun T => NdistL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) :=
  eps_form_fiveSixths (N := fun T => (NcountL χ T (2 * T) : ℝ))
    (lower := fun T => (NdistL χ T (2 * T) : ℝ)) (fun _ => Nat.cast_nonneg _)
    fun _ hl1 hl2 => (thmE_BC_mult_lam hq hprim (by linarith) hl2).2

end Dirichlet

end ThmE
end Zeta23

end
