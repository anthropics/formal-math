/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of the paper
"More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/
import Zeta23.ThmE.PPChi
import Zeta23.ThmE.MuMuChi
import Zeta23.ThmE.CrossMuPChi
import Zeta23.PrimeSideB.Traces
import Zeta23.PrimeSideA.Bridge

/-!
# [thm:traces] for L(s,chi) — the E3 assembly

Shares `concreteDataChiOf` and `concreteTraceFactsBaseChi` between the flat-top taper
(`concreteFactsChi` here) and the Montgomery–Taylor window (`Zeta23/ThmDE/Concrete.lean`).
-/

noncomputable section

open Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace ThmE

open Zeta23.PaperParams Zeta23.PrimeSide

/-- l ≤ ell1q q T for q ≥ 1, T > 0. -/
lemma l_le_ell1q {q : ℕ} (hq : 1 ≤ q) {T : ℝ} (hT : 0 < T) : Zeta23.l T ≤ ell1q q T := by
  unfold ell1q Zeta23.l
  have h1 : Real.log (T / (2 * π)) ≤ Real.log (q * T / (2 * π)) := by
    apply Real.log_le_log (by positivity)
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
    rw [div_le_div_iff_of_pos_right (by positivity)]
    nlinarith
  linarith [Zeta23.PaperParams.two_log_two_sub_one_pos]

/-- The data of the χ-[thm:traces] assembly (reuses `PrimeSide.Data` with zero pole terms). -/
abbrev DataChi (P : Params) := PrimeSide.Data P

/-- Hypotheses of the χ-assembly as an instance of `PrimeSide.FactsG (ell1q q)`. -/
abbrev FactsChi {P : Params} (q : ℕ) (D : DataChi P) : Prop := PrimeSide.FactsG (ell1q q) D

/-- `[thm:traces]` for `L(s, χ)`, assembled via `PrimeSide.tracesBoundsG_of_factsG`. -/
theorem tracesBoundsChi_of_factsChi {P : Params} {q : ℕ} {D : DataChi P} (h : FactsChi q D) :
    TracesBoundsChi P q D.aT D.trG D.trG2 D.Ncnt :=
  PrimeSide.tracesBoundsG_of_factsG h

/-! ## Concrete instantiation -/

section Concrete
variable (P : Params) (κ q : ℕ) (c : ℕ → ℂ)

lemma trGtChiA_concrete (T : ℝ) :
    trGtChiA κ q c (P.toSetting T) (P.localFun T) = trGtildeChi P κ q c T := rfl
lemma trGt2ChiA_concrete (T : ℝ) :
    trGt2ChiA κ q c (P.toSetting T) (P.localFun T) = trGtildeSqChi P κ q c T := rfl

/-- Concrete `DataChi P` for an arbitrary `LocalFun` family `loc : ℝ → LocalFun`. -/
def concreteDataChiOf (loc : ℝ → LocalFun) (Z : ZeroConfig) : DataChi P where
  aT := fun T => (loc T).a
  bT := fun T => (loc T).b
  trG := fun T => trGtChiA κ q c (P.toSetting T) (loc T)
  trG2 := fun T => trGt2ChiA κ q c (P.toSetting T) (loc T)
  Ncnt := fun T => (Z.N T (2 * T) : ℝ)
  Mtot := fun T => MtotalChiA κ q c (P.toSetting T) (loc T)
  Mmumu := fun T => Mform (loc T).Phi T (muq κ q) (muq κ q)
  MPP := fun T => Mform (loc T).Phi T (PXc c (P.X T)) (PXc c (P.X T))
  MmuP := fun T => Mform (loc T).Phi T (muq κ q) (PXc c (P.X T))
  MmuPi := fun _ => 0
  MPPi := fun _ => 0
  MPiPi := fun _ => 0
  intMu2 := fun T => ∫ τ in T..(2 * T), muq κ q τ ^ 2
  sumL2g := fun T => sumA2gCoprime q (P.X T) (loc T).g

/-- The concrete chi-data for the flat-top taper `P.localFun`. -/
def concreteDataChi (Z : ZeroConfig) : DataChi P := concreteDataChiOf P κ q c P.localFun Z

variable {P κ q c}

/-- H-RvM(chi) in the l-majorant form. -/
lemma rvm_evBound_chi {Z : ZeroConfig} (hR : RiemannVonMangoldtChi q Z) :
    EvBound (fun T => (Z.N T (2 * T) : ℝ) - T * ell1q q T / (2 * π)) Zeta23.l :=
  PrimeSide.rvm_evBound_gen hR.main

/-- Shared `TraceFactsBase (ell1q q)` builder for any concrete window family `loc : ℝ → LocalFun`
eventually satisfying `LocalHypsCore cϱ`. -/
theorem concreteTraceFactsBaseChi {cϱ : ℝ} {Z : ZeroConfig} {loc : ℝ → LocalFun}
    (hP : P.Valid) (hq : 1 ≤ q) (hcu : CoeffUnimodular q c) (inp : PaperInputsChi κ q c Z)
    (hLoc : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → LocalHypsCore cϱ (P.toSetting T) (loc T)) :
    TraceFactsBase (ell1q q) (concreteDataChiOf P κ q c loc Z) := by
  have hlam : 0 < P.lam ∧ P.lam ≤ 1 := ⟨hP.lam_pos, hP.lam_le_one⟩
  have hΓq := inp.Gamma
  have hcheb := inp.cheb
  have hc : CoeffOK q c := hcu.toCoeffOK
  have hreg := regime_nonneg hP
  obtain ⟨T₀, hT₀⟩ := hLoc
  refine ⟨hP.lam_pos, hP.lam_le_one, hP.one_le_w,
    (eventually_gt_atTop (0 : ℝ)).mono fun _ hT0 => l_le_ell1q hq hT0,
    rvm_evBound_chi inp.RvM, muints2_evBound hΓq.int_mu_sq, ?prop_trace,
    evBound_of_eventually ⟨T₀, hT₀⟩
      (lem_ends_chi (κ := κ) (q := q) (c := c) (cϱ := cϱ) (lam := P.lam) hΓq hcheb hc hlam hq)
      (hreg.mono fun _ ⟨_, hl, hlog, hL, hX⟩ =>
        mul_nonneg (mul_nonneg (mul_nonneg hL hl) hlog) (add_nonneg (sq_nonneg _) hX)),
    ?Msplit,
    evBound_of_eventually ⟨T₀, hT₀⟩
      (prop_mumu_chi (cϱ := cϱ) (lam := P.lam) hΓq hc hq hlam) (by
      filter_upwards [hreg, eventually_L_ge P hP.lam_pos 1] with _ _ hL1
      exact mul_nonneg (sq_nonneg _) (Real.log_nonneg hL1)),
    evBound_of_eventually ⟨T₀, hT₀⟩
      (prop_PP_chi (cϱ := cϱ) (lam := P.lam) hcheb inp.MV hcu hlam)
      (hreg.mono fun _ ⟨_, _, _, _, hX⟩ => mul_nonneg (sq_nonneg _) hX),
    evBound_of_eventually ⟨T₀, hT₀⟩
      (prop_cross_muP_chi_proved (cϱ := cϱ) (lam := P.lam) hΓq hcheb hc hq hlam)
      (hreg.mono fun _ ⟨_, hl, _, _, _⟩ => mul_nonneg hl (Real.sqrt_nonneg _)),
    EvBound.zero (hreg.mono fun _ ⟨_, hl, _, hL, _⟩ => mul_nonneg (mul_nonneg hl hL) (Real.sqrt_nonneg _)),
    EvBound.zero (hreg.mono fun _ ⟨_, _, _, hL, hX⟩ => mul_nonneg hL hX),
    EvBound.zero (hreg.mono fun _ ⟨hT, _, _, hL, hX⟩ => div_nonneg (mul_nonneg hL hX) hT)⟩
  case prop_trace =>
    obtain ⟨A, hA, T₁, hN⟩ := rvm_evBound_chi inp.RvM
    obtain ⟨C, T₂, hC⟩ := prop_trace_chi (κ := κ) (q := q) (c := c) (cϱ := cϱ) (lam := P.lam)
      hΓq hcheb hc hlam A hq
    refine ⟨max C 1, by positivity, max (max T₀ 1) (max T₁ T₂), fun T hT => ?_⟩
    have h0 : T₀ ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
    have hT1' : (1 : ℝ) ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
    have h1 : T₁ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
    have h2 : T₂ ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
    have hF := hT₀ T h0
    have hT0' : (0 : ℝ) < T := by linarith
    have hNT : |(Z.N T (2 * T) : ℝ) - T / (2 * π) * ell1q q T| ≤ A * Real.log T := by
      have hl : Zeta23.l T ≤ Real.log T := by
        rw [Assembly.log_eq_l_add hT0']
        linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 * π by nlinarith [Real.pi_gt_three])]
      have hN' := hN T h1
      simp only at hN'
      rw [show T * ell1q q T / (2 * π) = T / (2 * π) * ell1q q T by ring] at hN'
      exact hN'.trans (mul_le_mul_of_nonneg_left hl hA.le)
    have key := hC (P.toSetting T) (loc T) rfl h2 hF (Z.N T (2 * T) : ℝ) hNT
    exact key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg hF.L_pos.le (Real.sqrt_nonneg _)))
  case Msplit =>
    obtain ⟨T₁, hT₁⟩ := eq_Msplit_chi (κ := κ) (q := q) (c := c) (cϱ := cϱ) (lam := P.lam) hΓq hc hlam
    filter_upwards [eventually_ge_atTop T₀, eventually_ge_atTop T₁] with T h0 h1
    have hM := hT₁ (P.toSetting T) (loc T) rfl h1 (hT₀ T h0)
    change MtotalChiA κ q c (P.toSetting T) (loc T) = _ + 2 * 0 + 2 * 0 + 0
    rw [mul_zero, add_zero, add_zero, add_zero]
    exact hM

/-- FactsChi for the concrete data, from the chi-inputs together with the taper facts. -/
theorem concreteFactsChi {cϱ : ℝ} {Z : ZeroConfig} (hP : P.Valid) (hq : 1 ≤ q)
    (hcu : CoeffUnimodular q c) (inp : PaperInputsChi κ q c Z)
    (hLoc : LocalHypsEventually cϱ P) : FactsChi q (concreteDataChi P κ q c Z) := by
  have hlam : 0 < P.lam ∧ P.lam ≤ 1 := ⟨hP.lam_pos, hP.lam_le_one⟩
  obtain ⟨T₀, hT₀⟩ := id hLoc
  exact ⟨concreteTraceFactsBaseChi hP hq hcu inp ⟨T₀, fun T hT => (hT₀ T hT).toCore⟩,
    abdef_of_localHyps hLoc,
    sum_lower_evBound hLoc (sumA2gCoprime_lower (cϱ := cϱ) (lam := P.lam) (q := q) inp.chebq hlam),
    sum_upper_evBound hLoc (sumA2gCoprime_upper (cϱ := cϱ) (lam := P.lam) (q := q) inp.chebq hlam)⟩

/-- **[thm:traces] for L(s,χ), concrete.** -/
theorem thm_traces_chi {cϱ : ℝ} {Z : ZeroConfig} (hP : P.Valid) (hq : 1 ≤ q)
    (hcu : CoeffUnimodular q c) (inp : PaperInputsChi κ q c Z)
    (hLoc : LocalHypsEventually cϱ P) : ThmTracesHypChi P κ q c Z :=
  tracesBoundsChi_of_factsChi (concreteFactsChi hP hq hcu inp hLoc)

end Concrete

end ThmE
end Zeta23
