/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
  Part of the Zeta23 formalization of the paper
  "More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/
import Zeta23.PrimeSideB
import Zeta23.PrimeSideB.Concrete
import Zeta23.PrimeSideA
import Zeta23.PrimeSideB.PP

/-!
# [thm:traces] for the concrete data — instantiating the abstract assembly

* `PrimeSide.concreteDataOf P loc Z` and `PrimeSide.concreteTraceFactsBase` build the shared
  `Data P` and `TraceFactsBase ell1` for any concrete window family `loc : ℝ → LocalFun`
  eventually satisfying `LocalHypsCore cϱ` (used both for the flat-top taper `P.localFun`
  here and for the Montgomery–Taylor window `P.localFunD` in `Zeta23/ThmD/Concrete.lean`);
* `PrimeSide.concreteData P Z`, `PrimeSide.concreteFacts`, and `thm_traces_of_localHyps`
  specialize to `P.localFun`.
-/

noncomputable section

open Real Filter Topology MeasureTheory
open scoped BigOperators ArithmeticFunction

namespace Zeta23

namespace PrimeSide

open PaperParams

variable (P : Params)

/-- Concrete `Data P` for an arbitrary `LocalFun` family `loc : ℝ → LocalFun`. -/
def concreteDataOf (loc : ℝ → LocalFun) (Z : ZeroConfig) : Data P where
  aT := fun T => (loc T).a
  bT := fun T => (loc T).b
  trG := fun T => trGtA (P.toSetting T) (loc T)
  trG2 := fun T => trGt2A (P.toSetting T) (loc T)
  Ncnt := fun T => (Z.N T (2 * T) : ℝ)
  Mtot := fun T => MtotalA (P.toSetting T) (loc T)
  Mmumu := fun T => Mform (loc T).Phi T mu mu
  MPP := fun T => Mform (loc T).Phi T (PX (P.X T)) (PX (P.X T))
  MmuP := fun T => Mform (loc T).Phi T mu (PX (P.X T))
  MmuPi := fun T => Mform (loc T).Phi T mu (PiX (P.X T))
  MPPi := fun T => Mform (loc T).Phi T (PX (P.X T)) (PiX (P.X T))
  MPiPi := fun T => Mform (loc T).Phi T (PiX (P.X T)) (PiX (P.X T))
  intMu2 := fun T => ∫ τ in T..(2 * T), mu τ ^ 2
  sumL2g := fun T => sumA2g (P.X T) (loc T).g

/-- The concrete `Data P` for the flat-top taper `P.localFun`. -/
def concreteData (Z : ZeroConfig) : Data P := concreteDataOf P P.localFun Z

variable {P}

/-- From H-RvM (`C log T` form) for any density log `ell1f` to the `l`-form used by the assembly:
`log T ≤ 2 l` eventually. -/
lemma rvm_evBound_gen {Z : ZeroConfig} {ell1f : ℝ → ℝ}
    (hmain : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |(Z.N T (2 * T) : ℝ) - T / (2 * π) * ell1f T| ≤ C * Real.log T) :
    EvBound (fun T => (Z.N T (2 * T) : ℝ) - T * ell1f T / (2 * π)) l := by
  obtain ⟨C, T₀, hC⟩ := hmain
  refine ⟨2 * max C 1, by positivity, max T₀ (4 * π ^ 2), fun T hT => ?_⟩
  have hT4 : 4 * π ^ 2 ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := lt_of_lt_of_le (by positivity) hT4
  have h1 := hC T ((le_max_left _ _).trans hT)
  rw [show T / (2 * π) * ell1f T = T * ell1f T / (2 * π) by ring] at h1
  have hl : Real.log T ≤ 2 * l T := by
    unfold l
    rw [Real.log_div hT0.ne' (by positivity)]
    have : Real.log ((2 * π) ^ 2) ≤ Real.log T :=
      Real.log_le_log (by positivity) (by nlinarith only [hT4])
    rw [Real.log_pow] at this; push_cast at this; linarith only [this]
  have hlog0 : 0 ≤ Real.log T :=
    Real.log_nonneg (by nlinarith only [hT4, Real.pi_pos, Real.pi_gt_three])
  calc |(Z.N T (2 * T) : ℝ) - T * ell1f T / (2 * π)| ≤ C * Real.log T := h1
    _ ≤ max C 1 * Real.log T := mul_le_mul_of_nonneg_right (le_max_left _ _) hlog0
    _ ≤ max C 1 * (2 * l T) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 2 * max C 1 * l T := by ring

/-- From H-RvM (`C log T` form) to the `l`-form used by the assembly. -/
lemma rvm_evBound {Z : ZeroConfig} (hR : RiemannVonMangoldt Z) :
    EvBound (fun T => (Z.N T (2 * T) : ℝ) - T * ell1 T / (2 * π)) l :=
  rvm_evBound_gen hR.main

/-- Shared nonnegativity regime for `concreteTraceFactsBase` and `concreteTraceFactsBaseChi`. -/
lemma regime_nonneg (hP : P.Valid) :
    ∀ᶠ T in atTop, 0 ≤ T ∧ 0 ≤ l T ∧ 0 ≤ Real.log (l T) ∧ 0 ≤ P.L T ∧ 0 ≤ P.X T :=
  (regime_of P hP.lam_pos hP.lam_le_one).mono fun _ ⟨h1, h2, h3, h4, h5, _, _⟩ =>
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Shared `TraceFactsBase ell1` builder for any concrete window family `loc : ℝ → LocalFun`
eventually satisfying `LocalHypsCore cϱ`. -/
theorem concreteTraceFactsBase {cϱ : ℝ} {Z : ZeroConfig} {loc : ℝ → LocalFun}
    (hP : P.Valid) (inp : PaperInputs Z)
    (hLoc : ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → LocalHypsCore cϱ (P.toSetting T) (loc T)) :
    TraceFactsBase ell1 (concreteDataOf P loc Z) := by
  have hlam : 0 < P.lam ∧ P.lam ≤ 1 := ⟨hP.lam_pos, hP.lam_le_one⟩
  have hΓ := inp.Gamma
  have hcheb := inp.cheb
  have hreg := regime_nonneg hP
  obtain ⟨T₀, hT₀⟩ := hLoc
  refine ⟨hP.lam_pos, hP.lam_le_one, hP.one_le_w, Eventually.of_forall l_le_ell1,
    rvm_evBound inp.RvM, muints2_evBound hΓ.int_mu_sq, ?prop_trace,
    evBound_of_eventually ⟨T₀, hT₀⟩ (PrimeSide.lem_ends cϱ P.lam hΓ hcheb hlam)
      (hreg.mono fun _ ⟨_, hl, hlog, hL, hX⟩ =>
        mul_nonneg (mul_nonneg (mul_nonneg hL hl) hlog) (add_nonneg (sq_nonneg _) hX)),
    ?Msplit,
    evBound_of_eventually ⟨T₀, hT₀⟩ (PrimeSide.prop_mumu cϱ P.lam hΓ hcheb hlam) (by
      filter_upwards [hreg, eventually_L_ge P hP.lam_pos 1] with _ _ hL1
      exact mul_nonneg (sq_nonneg _) (Real.log_nonneg hL1)),
    evBound_of_eventually ⟨T₀, hT₀⟩
      (PrimeSide.prop_PP (cϱ := cϱ) (lam := P.lam) hcheb inp.MV hlam)
      (hreg.mono fun _ ⟨_, _, _, _, hX⟩ => mul_nonneg (sq_nonneg _) hX),
    evBound_of_eventually ⟨T₀, hT₀⟩ (PrimeSide.prop_cross_muP cϱ P.lam hΓ hcheb hlam)
      (hreg.mono fun _ ⟨_, hl, _, _, _⟩ => mul_nonneg hl (Real.sqrt_nonneg _)),
    evBound_of_eventually ⟨T₀, hT₀⟩ (PrimeSide.prop_cross_muPi cϱ P.lam hΓ hcheb hlam)
      (hreg.mono fun _ ⟨_, hl, _, hL, _⟩ => mul_nonneg (mul_nonneg hl hL) (Real.sqrt_nonneg _)),
    evBound_of_eventually ⟨T₀, hT₀⟩ (PrimeSide.prop_cross_PPi cϱ P.lam hΓ hcheb hlam)
      (hreg.mono fun _ ⟨_, _, _, hL, hX⟩ => mul_nonneg hL hX),
    evBound_of_eventually ⟨T₀, hT₀⟩ (PrimeSide.prop_cross_PiPi cϱ P.lam hΓ hcheb hlam)
      (hreg.mono fun _ ⟨hT, _, _, hL, hX⟩ => div_nonneg (mul_nonneg hL hX) hT)⟩
  case prop_trace =>
    obtain ⟨A, _, T₁, hN⟩ := rvm_evBound inp.RvM
    obtain ⟨C, T₂, hC⟩ := PrimeSide.prop_trace cϱ P.lam hΓ hcheb hlam A
    refine ⟨max C 1, by positivity, max T₀ (max T₁ T₂), fun T hT => ?_⟩
    have hF := hT₀ T ((le_max_left _ _).trans hT)
    have key := hC (P.toSetting T) (loc T) rfl
      (((le_max_right _ _).trans (le_max_right _ _)).trans hT) hF (Z.N T (2 * T) : ℝ)
      (hN T (((le_max_left _ _).trans (le_max_right _ _)).trans hT))
    exact key.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (mul_nonneg hF.L_pos.le (Real.sqrt_nonneg _)))
  case Msplit =>
    filter_upwards [eventually_ge_atTop T₀] with T hT
    exact eq_Msplit cϱ hΓ (P.toSetting T) (loc T) (hT₀ T hT)

lemma abdef_of_localHyps {cϱ : ℝ} (hLoc : LocalHypsEventually cϱ P) :
    ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ (P.localFun T).b ∧
      (P.localFun T).b ≤ (P.localFun T).a ∧ (P.localFun T).a ≤ 1 := by
  obtain ⟨T₀, hT₀⟩ := hLoc
  filter_upwards [eventually_ge_atTop T₀] with T hT
  exact ⟨(hT₀ T hT).b_lower, (hT₀ T hT).b_le_a, (hT₀ T hT).a_le_one⟩

lemma sum_lower_evBound {cϱ : ℝ} {sumF : ℝ → (ℝ → ℝ) → ℝ} (hLoc : LocalHypsEventually cϱ P)
    (h : ∃ C T₁ : ℝ, ∀ (p : Setting) (F : LocalFun), p.lam = P.lam → T₁ ≤ p.T →
      LocalHyps cϱ p F → (p.L - 2 * p.w) ^ 3 / 6 - C * p.L ^ 2 ≤ sumF p.X F.g) :
    EvBound (fun T => min (sumF (P.X T) (P.g T) - (P.L T - 2 * P.w) ^ 3 / 6) 0)
      (fun T => P.L T ^ 2) := by
  obtain ⟨T₀, hT₀⟩ := hLoc
  obtain ⟨C, T₁, hC⟩ := h
  refine ⟨max C 1, by positivity, max T₀ T₁, fun T hT => ?_⟩
  have key := hC (P.toSetting T) (P.localFun T) rfl ((le_max_right _ _).trans hT)
    (hT₀ T ((le_max_left _ _).trans hT))
  simp only [Params.toSetting_L, Params.toSetting_X, Params.toSetting_w, Params.localFun_g] at key
  rw [abs_of_nonpos (min_le_right _ _)]
  have hCL : C * P.L T ^ 2 ≤ max C 1 * P.L T ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  dsimp only
  rcases min_cases (sumF (P.X T) (P.g T) - (P.L T - 2 * P.w) ^ 3 / 6) 0 with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; linarith
  · rw [h]; simpa using (by positivity : 0 ≤ max C 1 * P.L T ^ 2)

lemma sum_upper_evBound {cϱ : ℝ} {sumF : ℝ → (ℝ → ℝ) → ℝ} (hLoc : LocalHypsEventually cϱ P)
    (h : ∃ C T₁ : ℝ, ∀ (p : Setting) (F : LocalFun), p.lam = P.lam → T₁ ≤ p.T →
      LocalHypsCore cϱ p F → sumF p.X F.g ≤ p.L ^ 3 / 6 + C * p.L ^ 2) :
    EvBound (fun T => max (sumF (P.X T) (P.g T) - P.L T ^ 3 / 6) 0) (fun T => P.L T ^ 2) := by
  obtain ⟨T₀, hT₀⟩ := hLoc
  obtain ⟨C, T₁, hC⟩ := h
  refine ⟨max C 1, by positivity, max T₀ T₁, fun T hT => ?_⟩
  have key := hC (P.toSetting T) (P.localFun T) rfl ((le_max_right _ _).trans hT)
    (hT₀ T ((le_max_left _ _).trans hT)).toCore
  simp only [Params.toSetting_L, Params.toSetting_X, Params.localFun_g] at key
  rw [abs_of_nonneg (le_max_right _ _)]
  have hCL : C * P.L T ^ 2 ≤ max C 1 * P.L T ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  exact max_le (by linarith) (by positivity)

/-- **`Facts` for the concrete data.** -/
theorem concreteFacts {cϱ : ℝ} {Z : ZeroConfig} (hP : P.Valid) (inp : PaperInputs Z)
    (hLoc : LocalHypsEventually cϱ P) : Facts (concreteData P Z) := by
  have hlam : 0 < P.lam ∧ P.lam ≤ 1 := ⟨hP.lam_pos, hP.lam_le_one⟩
  obtain ⟨T₀, hT₀⟩ := id hLoc
  exact ⟨concreteTraceFactsBase hP inp ⟨T₀, fun T hT => (hT₀ T hT).toCore⟩,
    abdef_of_localHyps hLoc,
    sum_lower_evBound hLoc (PrimeSide.sum_a2g_lower (cϱ := cϱ) (lam := P.lam) inp.cheb hlam),
    sum_upper_evBound hLoc (PrimeSide.sum_a2g_upper (cϱ := cϱ) (lam := P.lam) inp.cheb hlam)⟩

/-- **[thm:traces] for the concrete prime-side data**. -/
theorem thm_traces_of_localHyps {cϱ : ℝ} {Z : ZeroConfig} (hP : P.Valid) (inp : PaperInputs Z)
    (hLoc : LocalHypsEventually cϱ P) : ThmTracesHyp P Z :=
  tracesBounds_of_facts (concreteFacts hP inp hLoc)

end PrimeSide

end Zeta23

end
