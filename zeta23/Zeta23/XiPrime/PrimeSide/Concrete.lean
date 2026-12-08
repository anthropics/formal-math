/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization.

Zeta23/XiPrime/PrimeSide/Concrete.lean — ξ′ component, generalised-coefficient prime side: the
CONCRETE FactsXi instance.

Inputs:  P : Params with P.Valid and λ < 1;  an ADMISSIBLE WINDOW FAMILY win T (Zeta23.AdmWindow
at scale (P.L T, P.w), b ≥ 1/2 — the flat taper and the quartic window are instances, produced by
XiPrime/Window.lean);  a COEFFICIENT FAMILY with CoeffFamily.Hyps (XiPrime/Statement.lean §3;
XiPrime/Coeff.lean proves it for C(N; L_T), D₁);  the pole weight cΠ (1 for ξ′, 2 for Z′);  any
count Ncnt with Ncnt = Tℓ₁/2π + O(l);  H-Γ;  H-MV;  and [prop:PP] for P_c as the named input
'PPInput' (discharged by Zeta23/XiPrime/PrimeSide/PP.lean).
Output: FactsXi for the concrete data, hence (Traces.lean) TracesBoundsXi and the δ-form moments.
-/
import Zeta23.XiPrime.Statement
import Zeta23.XiPrime.PrimeSide.Traces
import Zeta23.XiPrime.PrimeSide.Cross
import Zeta23.XiPrime.PrimeSide.Trace
import Zeta23.XiPrime.PrimeSide.Abel
import Zeta23.ThmD.WindowLocalHyps
import Zeta23.ThmD.Window
import Zeta23.PrimeSideB.Concrete

noncomputable section

open Real Filter Topology MeasureTheory Set
open scoped BigOperators

namespace Zeta23
namespace XiPrime

open PrimeSide PaperParams

/-! ## Named coefficient sums and the [prop:PP] input -/

/-- the diagonal `Σ_{N≤X} ‖c_N‖²/N · g(log N)` -/
def sumW2g (c : ℕ → ℂ) (X : ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, ‖c n‖ ^ 2 / n * g (Real.log n)

/-- `Σ_{N≤X} ‖c_N‖²/N` -/
def sumSqDivW (c : ℕ → ℂ) (X : ℝ) : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, ‖c n‖ ^ 2 / n

/-- `Σ_{N≤X} ‖c_N‖²` -/
def sumSqW (c : ℕ → ℂ) (X : ℝ) : ℝ := ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, ‖c n‖ ^ 2

lemma sumSqDivW_nonneg (c : ℕ → ℂ) (X : ℝ) : 0 ≤ sumSqDivW c X :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
lemma sumSqW_nonneg (c : ℕ → ℂ) (X : ℝ) : 0 ≤ sumSqW c X :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **[prop:PP] for P_c as a named input** (the 𝒟/𝒪₁/𝒪₂ split + Montgomery–Vaughan for a
Dirichlet polynomial with arbitrary coefficients; proved in Zeta23/XiPrime/PrimeSide/PP.lean):
for every H-MV constant `C` and taper class `cϱ` there is `K` with, for all (p, F) under LocalHypsCore,
`T ≥ 1`, and all `c` with `c 1 = 0`:
`|𝓜[P_c,P_c] − (T/π)·Σ‖c_N‖²/N·g(log N)| ≤ K·L·(Σ‖c‖²/N + Σ‖c‖² + S₁(c)²)`. -/
def PPInput : Prop :=
  ∀ (C cϱ : ℝ), Zeta23.MVHilbert C → 0 < C → ∃ K : ℝ, ∀ (p : Setting) (F : LocalFun) (c : ℕ → ℂ),
    LocalHypsCore cϱ p F → 1 ≤ p.T → c 1 = 0 →
    |Mform F.Phi p.T (Pc p.X c) (Pc p.X c) - p.T / π * sumW2g c p.X F.g|
      ≤ K * p.L * (sumSqDivW c p.X + sumSqW c p.X + S1 c p.X ^ 2)

/-! ## The concrete data -/

/-- an admissible window family at scale `(P.L T, P.w)` with `b ≥ 1/2`, eventually in `T`. -/
def AdmFamily (P : Params) (win : ℝ → ℝ → ℝ) (cW : ℝ) : Prop :=
  ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    AdmWindow (win T) (P.L T) P.w cW ∧ 1 / 2 ≤ AdmWindow.bv (win T) (P.L T)

section Data
variable (P : Params) (win : ℝ → ℝ → ℝ) (Fam : CoeffFamily) (cPi : ℝ) (Ncnt : ℝ → ℝ)

/-- taper data of the window at height `T`. -/
abbrev Fw (T : ℝ) : LocalFun := AdmWindow.localFun (win T) (P.L T)

/-- the concrete ξ′ prime-side data for (P, window family, coefficient family, pole weight). -/
def concreteData : DataXi P where
  aT := fun T => AdmWindow.av (win T) (P.L T)
  bT := fun T => AdmWindow.bv (win T) (P.L T)
  JT := fun T => JD Fam.D (AdmWindow.gv (win T)) (P.L T) (l T)
  trG := fun T => trGtW cPi (Fam.c T) (P.toSetting T) (Fw P win T)
  trG2 := fun T => trGt2W cPi (Fam.c T) (P.toSetting T) (Fw P win T)
  Ncnt := Ncnt
  Mtot := fun T => MtotalW cPi (Fam.c T) (P.toSetting T) (Fw P win T)
  Mmumu := fun T => Mform (Fw P win T).Phi T Zeta23.mu Zeta23.mu
  MPP := fun T => Mform (Fw P win T).Phi T (Pc (P.X T) (Fam.c T)) (Pc (P.X T) (Fam.c T))
  MmuP := fun T => Mform (Fw P win T).Phi T Zeta23.mu (Pc (P.X T) (Fam.c T))
  MmuPi := fun T => cPi * Mform (Fw P win T).Phi T Zeta23.mu (Zeta23.PiX (P.X T))
  MPPi := fun T => cPi * Mform (Fw P win T).Phi T (Pc (P.X T) (Fam.c T)) (Zeta23.PiX (P.X T))
  MPiPi := fun T => cPi ^ 2 * Mform (Fw P win T).Phi T (Zeta23.PiX (P.X T)) (Zeta23.PiX (P.X T))
  intMu2 := fun T => ∫ τ in T..(2 * T), Zeta23.mu τ ^ 2
  sumL2g := fun T => sumW2g (Fam.c T) (P.X T) (AdmWindow.gv (win T))

end Data

/-! ## Eventual facts: regime, taper hypotheses, coefficient sizes -/

section Facts
variable {P : Params} {win : ℝ → ℝ → ℝ} {Fam : CoeffFamily} {cPi cW : ℝ} {Ncnt : ℝ → ℝ}

lemma regime_eventually (hP : P.Valid) : ∀ᶠ T in atTop,
    1 ≤ T ∧ 1 ≤ l T ∧ 1 ≤ Real.log (l T) ∧ 1 ≤ P.L T ∧ 2 ≤ P.X T ∧ P.L T ≤ l T
      ∧ P.X T ≤ Real.exp (l T) :=
  (regime_of P hP.lam_pos hP.lam_le_one).mono fun _ ⟨h1, h2, h3, h4, _, hLl, _⟩ =>
    ⟨h1, h2, h3, h4, (by linarith [Real.add_one_le_exp (1:ℝ)] : (2:ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.2 h4),
      hLl, Real.exp_le_exp.2 hLl⟩

/-- the taper hypotheses of §5 for the window family, eventually. -/
lemma localHypsCore_eventually (hP : P.Valid) (hwin : AdmFamily P win cW) :
    ∃ T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T → LocalHypsCore cW (P.toSetting T) (Fw P win T) := by
  obtain ⟨T₀, hT₀⟩ := hwin; obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 (regime_eventually hP)
  refine ⟨max T₀ T₂, fun T hT => ?_⟩
  obtain ⟨hW, hb⟩ := hT₀ T ((le_max_left _ _).trans hT)
  obtain ⟨-, hl, -, -, hX, -, -⟩ := hT₂ T ((le_max_right _ _).trans hT)
  exact AdmWindow.localHypsCore (P.toSetting T) hW hP.lam_pos hP.lam_le_one hl (by show 1 ≤ P.X T; linarith) hb

/-- S₁ ≤ C₁ √X · l at x = X, eventually (from H1). -/
lemma S1_eventually (hP : P.Valid) (hF : Fam.Hyps) : ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ᶠ T in atTop,
    S1 (Fam.c T) (P.X T) ≤ C₁ * Real.sqrt (P.X T) * l T := by
  obtain ⟨C, T₀, hC⟩ := hF.H1
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [regime_eventually hP, eventually_ge_atTop T₀] with T ⟨_, hl, _, _, hX2, _, hXe⟩ hT
  exact (hC T hT (P.X T) hX2 hXe).trans (by nlinarith [le_max_left C 0, show 0 ≤ Real.sqrt (P.X T) * l T by positivity])

/-- Σ‖c‖² ≤ C₂ X l² at x = X, eventually (from H2). -/
lemma sumSq_eventually (hP : P.Valid) (hF : Fam.Hyps) : ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ᶠ T in atTop,
    sumSqW (Fam.c T) (P.X T) ≤ C₂ * P.X T * l T ^ 2 := by
  obtain ⟨C, T₀, hC⟩ := hF.H2
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  filter_upwards [regime_eventually hP, eventually_ge_atTop T₀] with T ⟨_, hl, _, _, hX2, _, hXe⟩ hT
  exact (hC T hT (P.X T) hX2 hXe).trans (by nlinarith [le_max_left C 0, show 0 ≤ P.X T * l T ^ 2 by positivity])

/-- a bound for the density on [0,1]. -/
lemma D_bound (hF : Fam.Hyps) : ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ Icc (0:ℝ) 1, |Fam.D s| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF.D_cont.continuousOn (s := Icc 0 1))
  exact ⟨max M 0, le_max_right _ _, fun s hs => (Real.norm_eq_abs _ ▸ hM s hs).trans (le_max_left _ _)⟩

/-- Σ‖c‖²/N ≤ C₃ l² at x = X, eventually (from H3 with ε = 1 and the boundedness of D). -/
lemma sumSqDiv_eventually (hP : P.Valid) (hF : Fam.Hyps) : ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ᶠ T in atTop,
    sumSqDivW (Fam.c T) (P.X T) ≤ C₃ * l T ^ 2 := by
  obtain ⟨M, hM0, hM⟩ := D_bound hF; obtain ⟨T₀, hT₀⟩ := hF.H3 1 one_pos
  refine ⟨M + 1, by positivity, ?_⟩
  filter_upwards [regime_eventually hP, eventually_ge_atTop T₀] with T ⟨_, hl, _, hL, _, hLl, _⟩ hT
  have hl0 : 0 < l T := by linarith
  have h := hT₀ T hT (P.L T) (by linarith) hLl
  rw [show Real.exp (P.L T) = P.X T from rfl] at h
  have hq0 : 0 ≤ P.L T / l T := by positivity
  have hq1 : P.L T / l T ≤ 1 := (div_le_one hl0).2 hLl
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := P.L T / l T)
    (f := Fam.D) (C := M) fun x hx => by
      rw [Set.uIoc_of_le hq0] at hx; rw [Real.norm_eq_abs]; exact hM x ⟨hx.1.le, hx.2.trans hq1⟩
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hq0] at hI
  show ∑ n ∈ Finset.Ioc 0 ⌊P.X T⌋₊, ‖Fam.c T n‖ ^ 2 / n ≤ (M + 1) * l T ^ 2
  nlinarith [(abs_le.1 h).2, (abs_le.1 (show |∫ s in (0:ℝ)..(P.L T / l T), Fam.D s| ≤ M by nlinarith)).2, sq_nonneg (l T)]

/-- C¹ facts for the window moment `g = v² ⋆ v²` of an admissible window. -/
lemma gv_deriv_facts {v : ℝ → ℝ} {L w c : ℝ} (hW : AdmWindow v L w c) :
    Differentiable ℝ (AdmWindow.gv v) ∧ Continuous (deriv (AdmWindow.gv v))
      ∧ ∀ y : ℝ, |deriv (AdmWindow.gv v) y| ≤ 2 :=
  autocorr_deriv_facts ((hW.contDiff.pow 2).of_le (by norm_num)) hW.sq_hasCompactSupport hW.sq_even
    (fun u => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hW.nonneg u, hW.le_one u]) hW.l1_deriv_sq

/-! ## The concrete FactsXi -/

/-- generic bridge: an EventuallyAtCore-type bound, specialised to the window family, is an
eventual pointwise bound in T. -/
lemma eventually_of_core {T₁ : ℝ} (hT₁ : ∀ T : ℝ, T₁ ≤ T → LocalHypsCore cW (P.toSetting T) (Fw P win T))
    {Q : Setting → LocalFun → Prop} {T₀ : ℝ}
    (h : ∀ (p : Setting) (F : LocalFun), p.lam = P.lam → T₀ ≤ p.T → LocalHypsCore cW p F → Q p F) :
    ∀ᶠ T in atTop, Q (P.toSetting T) (Fw P win T) := by
  filter_upwards [eventually_ge_atTop (max T₀ T₁)] with T hT
  exact h _ _ rfl ((le_max_left _ _).trans hT) (hT₁ T ((le_max_right _ _).trans hT))

private lemma evBound_const_mul_of_core {T₁ : ℝ}
    (hT₁ : ∀ T : ℝ, T₁ ≤ T → LocalHypsCore cW (P.toSetting T) (Fw P win T))
    {f g : Setting → LocalFun → ℝ} {C T₂ : ℝ}
    (hC : ∀ (p : Setting) (F : LocalFun), p.lam = P.lam → T₂ ≤ p.T → LocalHypsCore cW p F →
      |f p F| ≤ C * g p F)
    (hg : ∀ᶠ T in atTop, 0 ≤ g (P.toSetting T) (Fw P win T)) (a : ℝ) :
    EvBound (fun T => a * f (P.toSetting T) (Fw P win T))
      (fun T => g (P.toSetting T) (Fw P win T)) :=
  EvBound.of_eventually_le_nonneg (|a| * max C 0) (by
    filter_upwards [eventually_of_core hT₁ hC, hg] with T h hx
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
      (abs_nonneg _)) hg

private lemma concrete_prop_trace (hP : P.Valid) {T₁ : ℝ}
    (hT₁ : ∀ T : ℝ, T₁ ≤ T → LocalHypsCore cW (P.toSetting T) (Fw P win T))
    (hF : Fam.Hyps) (hΓ : Zeta23.GammaFacts)
    (hN : EvBound (fun T => Ncnt T - T * ell1 T / (2 * π)) l) :
    EvBound (fun T => trGtW cPi (Fam.c T) (P.toSetting T) (Fw P win T)
        - AdmWindow.av (win T) (P.L T) * P.L T * Ncnt T)
      (fun T => P.L T * Real.sqrt (P.X T) * l T) := by
  obtain ⟨C₁, hC₁0, hS1⟩ := S1_eventually hP hF
  obtain ⟨A, _, hNA⟩ := hN.eventually_le
  obtain ⟨C, _, hC⟩ := prop_trace_W cW P.lam hΓ ⟨hP.lam_pos, hP.lam_le_one⟩ cPi A
  refine EvBound.of_eventually_le_nonneg (max C 0 * (1 + C₁)) ?_
    ((regime_eventually hP).mono fun _ ⟨_, hl, _, hL, _, _, _⟩ => by positivity)
  filter_upwards [eventually_of_core hT₁ (fun p F hl hT hF' => fun c => hC p F c hl hT hF'),
    hNA, hS1, regime_eventually hP] with T h hNT hS1T ⟨_, hl, _, hL, _, _, _⟩
  have hS0 := S1_nonneg (Fam.c T) (P.X T)
  refine ((h (Fam.c T) (hF.c_one T) (Ncnt T) hNT).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))).trans ?_
  calc max C 0 * (P.L T * Real.sqrt (P.X T) + P.L T * S1 (Fam.c T) (P.X T))
      ≤ max C 0 * (P.L T * Real.sqrt (P.X T) + P.L T * (C₁ * Real.sqrt (P.X T) * l T)) := by gcongr
    _ ≤ max C 0 * (1 + C₁) * (P.L T * Real.sqrt (P.X T) * l T) := by
        linarith [mul_nonneg (mul_nonneg (le_max_right C 0) (show 0 ≤ P.L T * Real.sqrt (P.X T) by positivity))
          (show (0:ℝ) ≤ l T - 1 by linarith)]

private lemma concrete_lem_ends (hP : P.Valid) {T₁ : ℝ}
    (hT₁ : ∀ T : ℝ, T₁ ≤ T → LocalHypsCore cW (P.toSetting T) (Fw P win T))
    (hF : Fam.Hyps) (hΓ : Zeta23.GammaFacts) :
    EvBound (fun T => trGt2W cPi (Fam.c T) (P.toSetting T) (Fw P win T)
        - MtotalW cPi (Fam.c T) (P.toSetting T) (Fw P win T)) (Rxi P) := by
  obtain ⟨C₁, hC₁0, hS1⟩ := S1_eventually hP hF
  obtain ⟨C, _, hC⟩ := lem_ends_W (cϱ := cW) hΓ ⟨hP.lam_pos, hP.lam_le_one⟩ cPi
  set K := 2 * (6 + 3 * |cPi - 1| + C₁) ^ 2
  refine EvBound.of_eventually_le_nonneg (max C 0 * K) ?_
    ((regime_eventually hP).mono fun _ ⟨_, hl, hlog, hL, hX2, _, _⟩ => by unfold Rxi; positivity)
  filter_upwards [eventually_of_core hT₁ (fun p F hl hT hF' => fun c => hC p F c hl hT hF'),
    hS1, regime_eventually hP] with T h hS1T ⟨_, hl, hlog, hL, hX2, _, _⟩
  have hB : BcW cPi (Fam.c T) (P.toSetting T) ^ 2 ≤ K * (l T ^ 2 * (1 + P.X T)) :=
    BcW_sq_le (cPi := cPi) (c := Fam.c T) (p := P.toSetting T) hl (by show 1 ≤ P.X T; linarith) hC₁0 hS1T
  exact (((h (Fam.c T)).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by positivity : 0 ≤ P.L T * l T * Real.log (l T)))
      (le_max_right C 0))).trans_eq (by unfold Rxi; simp only [Params.toSetting_L, Params.toSetting_l]; ring)

private lemma concrete_prop_PP (hP : P.Valid) {T₁ : ℝ}
    (hT₁ : ∀ T : ℝ, T₁ ≤ T → LocalHypsCore cW (P.toSetting T) (Fw P win T))
    (hF : Fam.Hyps) (hMV : ∃ C : ℝ, 0 < C ∧ Zeta23.MVHilbert C) (hPP : PPInput) :
    EvBound (fun T => Mform (Fw P win T).Phi T (Pc (P.X T) (Fam.c T)) (Pc (P.X T) (Fam.c T))
        - T / π * sumW2g (Fam.c T) (P.X T) (AdmWindow.gv (win T)))
      (fun T => P.L T * l T ^ 2 * P.X T) := by
  obtain ⟨C₁, _, hS1⟩ := S1_eventually hP hF; obtain ⟨C₂, _, hS2⟩ := sumSq_eventually hP hF
  obtain ⟨C₃, hC₃0, hS3⟩ := sumSqDiv_eventually hP hF
  obtain ⟨CMV, hCMV, hMV'⟩ := hMV; obtain ⟨K, hK⟩ := hPP CMV cW hMV' hCMV
  refine EvBound.of_eventually_le_nonneg (max K 0 * (C₃ + C₂ + C₁ ^ 2)) ?_
    ((regime_eventually hP).mono fun _ ⟨_, _, _, hL, hX2, _, _⟩ => by positivity)
  filter_upwards [eventually_atTop.2 ⟨T₁, hT₁⟩, hS1, hS2, hS3, regime_eventually hP]
    with T hF' hS1T hS2T hS3T ⟨hT1, _, _, hL, hX2, _, _⟩
  have hsum0 : 0 ≤ sumSqDivW (Fam.c T) (P.X T) + sumSqW (Fam.c T) (P.X T) + S1 (Fam.c T) (P.X T) ^ 2 := by
    have := sumSqDivW_nonneg (Fam.c T) (P.X T); have := sumSqW_nonneg (Fam.c T) (P.X T); positivity
  have hS1sq : S1 (Fam.c T) (P.X T) ^ 2 ≤ C₁ ^ 2 * P.X T * l T ^ 2 :=
    (pow_le_pow_left₀ (S1_nonneg _ _) hS1T 2).trans_eq (by rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)])
  calc _ ≤ K * P.L T * (sumSqDivW (Fam.c T) (P.X T) + sumSqW (Fam.c T) (P.X T) + S1 (Fam.c T) (P.X T) ^ 2) :=
        hK (P.toSetting T) (Fw P win T) (Fam.c T) hF' hT1 (hF.c_one T)
    _ ≤ max K 0 * P.L T * (sumSqDivW (Fam.c T) (P.X T) + sumSqW (Fam.c T) (P.X T) + S1 (Fam.c T) (P.X T) ^ 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)) hsum0
    _ ≤ max K 0 * P.L T * (C₃ * l T ^ 2 + C₂ * P.X T * l T ^ 2 + C₁ ^ 2 * P.X T * l T ^ 2) := by gcongr
    _ ≤ max K 0 * P.L T * (C₃ * P.X T * l T ^ 2 + C₂ * P.X T * l T ^ 2 + C₁ ^ 2 * P.X T * l T ^ 2) := by
        gcongr; nlinarith [mul_nonneg hC₃0 (sq_nonneg (l T))]
    _ = max K 0 * (C₃ + C₂ + C₁ ^ 2) * (P.L T * l T ^ 2 * P.X T) := by ring

private lemma concrete_sumJ (hP : P.Valid) (hwin : AdmFamily P win cW) (hF : Fam.Hyps) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      |sumW2g (Fam.c T) (P.X T) (AdmWindow.gv (win T))
        - P.L T ^ 3 / 2 * JD Fam.D (AdmWindow.gv (win T)) (P.L T) (l T)|
      ≤ ε * (l T ^ 2 * P.L T) := fun ε hε => by
  obtain ⟨Tw, hTw⟩ := hwin; obtain ⟨T₀, hT₀⟩ := hF.H3 (ε / 2) (by positivity)
  filter_upwards [eventually_atTop.2 ⟨Tw, hTw⟩, regime_eventually hP, eventually_ge_atTop T₀]
    with T ⟨hW, _⟩ ⟨_, hl, _, hL, _, hLl, _⟩ hT
  obtain ⟨hl0, hL0⟩ : 0 < l T ∧ 0 < P.L T := ⟨by linarith, by linarith⟩
  have hg := gv_deriv_facts hW
  have key := abel_sum_density (c := fun k => ‖Fam.c T k‖ ^ 2 / k) (by simp) hF.D_cont hl0 hL0
    (fun t ht1 ht2 => by
      have ht0 : 0 < t := by linarith
      have hyL : Real.log t ≤ P.L T := by rw [← Real.log_exp (P.L T)]; exact Real.log_le_log ht0 ht2
      simpa [Real.exp_log ht0] using hT₀ T hT (Real.log t) (Real.log_nonneg ht1) (hyL.trans hLl))
    hg.1 hg.2.1 hg.2.2 (fun y hy => hW.gv_eq_zero (by rw [abs_of_nonneg (by linarith)]; exact hy))
  rw [show P.L T ^ 3 / 2 * JD Fam.D (AdmWindow.gv (win T)) (P.L T) (l T)
      = l T * ∫ y in (0:ℝ)..(P.L T), (Fam.D (y / l T) * AdmWindow.gv (win T) y) by unfold JD; field_simp]
  exact (show |sumW2g (Fam.c T) (P.X T) (AdmWindow.gv (win T)) - _| ≤ _ from key).trans_eq (by ring)

private lemma concrete_cross_muP (hP : P.Valid) {T₁ : ℝ}
    (hT₁ : ∀ T : ℝ, T₁ ≤ T → LocalHypsCore cW (P.toSetting T) (Fw P win T))
    (hF : Fam.Hyps) (hΓ : Zeta23.GammaFacts) :
    EvBound (fun T => Mform (Fw P win T).Phi T Zeta23.mu (Pc (P.X T) (Fam.c T)))
      (fun T => P.L T * l T ^ 2 * Real.sqrt (P.X T)) := by
  obtain ⟨C₁, _, hS1⟩ := S1_eventually hP hF
  obtain ⟨C, _, hC⟩ := cross_muPc (cϱ := cW) hΓ ⟨hP.lam_pos, hP.lam_le_one⟩
  refine EvBound.of_eventually_le_nonneg (max C 0 * C₁) ?_
    ((regime_eventually hP).mono fun _ ⟨_, _, _, hL, _, _, _⟩ => by positivity)
  filter_upwards [eventually_of_core hT₁ (fun p F hl hT hF' => fun c hc => hC p F c hl hT hF' hc),
    hS1, regime_eventually hP] with T h hS1T ⟨_, hl, _, hL, _, _, _⟩
  have hS0 := S1_nonneg (Fam.c T) (P.X T)
  exact (((h (Fam.c T) (hF.c_one T)).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hS1T (by positivity : 0 ≤ l T * P.L T))
      (le_max_right C 0))).trans_eq (by simp only [Params.toSetting_L, Params.toSetting_l]; ring)

private lemma concrete_cross_PPi (hP : P.Valid) {T₁ : ℝ}
    (hT₁ : ∀ T : ℝ, T₁ ≤ T → LocalHypsCore cW (P.toSetting T) (Fw P win T))
    (hF : Fam.Hyps) :
    EvBound (fun T => cPi * Mform (Fw P win T).Phi T (Pc (P.X T) (Fam.c T)) (Zeta23.PiX (P.X T)))
      (fun T => P.L T * P.X T * l T) := by
  obtain ⟨C₁, _, hS1⟩ := S1_eventually hP hF
  refine EvBound.of_eventually_le_nonneg (|cPi| * 6 * C₁) ?_
    ((regime_eventually hP).mono fun _ ⟨_, hl, _, hL, hX2, _, _⟩ => by positivity)
  filter_upwards [eventually_atTop.2 ⟨T₁, hT₁⟩, hS1, regime_eventually hP]
    with T hF' hS1T ⟨hT1, hl, _, hL, hX2, _, _⟩
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left ((cross_PcPi_le hF' (by show 0 < T; linarith) (Fam.c T)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS1T (by norm_num : (0:ℝ) ≤ 6))
      (by positivity : 0 ≤ P.L T * Real.sqrt (P.X T)))) (abs_nonneg _)).trans_eq
    (by simp only [Params.toSetting_L, Params.toSetting_X]
        rw [show |cPi| * (6 * (C₁ * Real.sqrt (P.X T) * l T) * (P.L T * Real.sqrt (P.X T)))
          = |cPi| * 6 * C₁ * (P.L T * (Real.sqrt (P.X T) * Real.sqrt (P.X T)) * l T) by ring,
          Real.mul_self_sqrt (by linarith)])

/-- **FactsXi for the concrete data.** -/
theorem concreteFacts (hP : P.Valid) (hlam1 : P.lam < 1) (hwin : AdmFamily P win cW)
    (hF : Fam.Hyps) (hΓ : Zeta23.GammaFacts) (hMV : ∃ C : ℝ, 0 < C ∧ Zeta23.MVHilbert C)
    (hPP : PPInput) (hN : EvBound (fun T => Ncnt T - T * ell1 T / (2 * π)) l) :
    FactsXi (concreteData P win Fam cPi Ncnt) := by
  have hlam : 0 < P.lam ∧ P.lam ≤ 1 := ⟨hP.lam_pos, hP.lam_le_one⟩
  have hcheb := Zeta23.Cheb.chebyshevMertens
  obtain ⟨T₁, hT₁⟩ := localHypsCore_eventually hP hwin
  obtain ⟨Tw, hTw⟩ := id hwin
  have hreg := regime_eventually hP
  refine
    { lam_pos := hP.lam_pos
      lam_le_one := hlam1.le
      lam_lt_one := hlam1
      one_le_w := hP.one_le_w
      ell1_ge := Eventually.of_forall fun _ => l_le_ell1 _
      ab_range := ?ab
      rvm := hN
      muints2 := muints2_evBound hΓ.int_mu_sq
      prop_trace := concrete_prop_trace hP hT₁ hF hΓ hN
      lem_ends := concrete_lem_ends hP hT₁ hF hΓ
      Msplit := (eventually_atTop.2 ⟨T₁, hT₁⟩).mono fun T hF' =>
        eq_Msplit_W hΓ cPi (Fam.c T) (P.toSetting T) (Fw P win T) hF'
      prop_mumu := evBound_of_eventually ⟨T₁, hT₁⟩ (PrimeSide.prop_mumu cW P.lam hΓ hcheb hlam)
        (hreg.mono fun _ ⟨_, _, _, hL, _, _, _⟩ => mul_nonneg (sq_nonneg _) (Real.log_nonneg hL))
      prop_PP := concrete_prop_PP hP hT₁ hF hMV hPP
      sumJ := concrete_sumJ hP hwin hF
      cross_muP := concrete_cross_muP hP hT₁ hF hΓ
      cross_muPi := let ⟨_, _, hC⟩ := PrimeSide.prop_cross_muPi cW P.lam hΓ hcheb hlam
        evBound_const_mul_of_core hT₁ hC
          (hreg.mono fun T ⟨_, hl, _, hL, _, _, _⟩ => by show 0 ≤ l T * P.L T * Real.sqrt (P.X T); positivity) cPi
      cross_PPi := concrete_cross_PPi hP hT₁ hF
      cross_PiPi := let ⟨_, _, hC⟩ := PrimeSide.prop_cross_PiPi cW P.lam hΓ hcheb hlam
        evBound_const_mul_of_core hT₁ hC
          (hreg.mono fun T ⟨hT1, _, _, hL, hX2, _, _⟩ => by show 0 ≤ P.L T * P.X T / T; positivity) (cPi ^ 2) }
  case ab =>
    filter_upwards [eventually_atTop.2 ⟨Tw, hTw⟩, hreg] with T ⟨hW, hb⟩ ⟨_, hl, _, hL, _, hLl, _⟩
    have hl0 : 0 < l T := by linarith
    refine ⟨hb, hW.bv_le_av, hW.av_le_one, mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by linarith) fun y hy => mul_nonneg
        (hF.D_nonneg _ ⟨div_nonneg hy.1 hl0.le, (div_le_one hl0).mpr (hy.2.trans hLl)⟩) (hW.gv_nonneg y))⟩

/-- **The ξ′ two-trace package for the concrete data** (window family × coefficient family). -/
theorem tracesBoundsXi_concrete (hP : P.Valid) (hlam1 : P.lam < 1) (hwin : AdmFamily P win cW)
    (hF : Fam.Hyps) (hΓ : Zeta23.GammaFacts) (hMV : ∃ C : ℝ, 0 < C ∧ Zeta23.MVHilbert C)
    (hPP : PPInput) (hN : EvBound (fun T => Ncnt T - T * ell1 T / (2 * π)) l) :
    TracesBoundsXi P (concreteData P win Fam cPi Ncnt).aT (concreteData P win Fam cPi Ncnt).bT
      (concreteData P win Fam cPi Ncnt).JT (concreteData P win Fam cPi Ncnt).trG
      (concreteData P win Fam cPi Ncnt).trG2 Ncnt :=
  tracesBoundsXi_of_factsXi (concreteFacts hP hlam1 hwin hF hΓ hMV hPP hN)

end Facts

end XiPrime
end Zeta23
