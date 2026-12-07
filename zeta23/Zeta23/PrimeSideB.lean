/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization of the paper
"More than two thirds of the zeros of the Riemann zeta function lie on the critical line".
-/
import Zeta23.PrimeSideTemp
import Zeta23.Assembly.Growth
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Prime side, part B: [prop:PP] and the assembly of Theorem [thm:traces]

Paper §5 ("The prime side: magnitude"), subsections "Evaluation of 𝓜" and "Summary".

Contents
* §0 glue between the explicit-constant interface shape `EvBound` and Mathlib's `IsBigO`.
* §1 `Zeta23.PaperParams`: elementary facts about the scalar parameters `l, ℓ₁, L, X, λ₁, 𝓔_T`
  of `Defs.lean` (growth, positivity, `𝓔_T → 0`).  Pure real analysis, no hypotheses.
* §2 `Zeta23.PrimeSide.Facts` / `Zeta23.PrimeSide.tracesBounds_of_facts`: the proof of [thm:traces]
  ([eq:tr1], [eq:tr2], [eq:ratio], second forms) from the five sub-results of §5 + [eq:muints] (H-Γ)
  + [eq:RvM] (H-RvM) + [eq:abdef] (Taper), all taken as hypotheses on abstract real functions of `T`.
  This is where the paper's constants `ℓ₁² + L²/3` and `F(λ₁)` are checked.
* §3 [prop:PP]: `𝓜[P_X,P_X] = (T/π) Σ_{n≤X} Λ(n)²/n · g(log n) + O(L² X)` and the sandwich
  `(L−2w)³/6 + O(L²) ≤ Σ a_n² g(y_n) ≤ L³/6 + O(L²)` — over the concrete definitions of `Defs.lean`
  and `Mform`.
-/

noncomputable section

open Real Filter Asymptotics Topology

namespace Zeta23

/-! ## §0.  Explicit-constant ↔ `IsBigO` glue -/

namespace EvBound

lemma isBigO {f g : ℝ → ℝ} (h : EvBound f g) : f =O[atTop] g := by
  obtain ⟨C, hC, T₀, hT⟩ := h
  exact IsBigO.of_bound C <| (eventually_ge_atTop T₀).mono fun T hT' => by
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hT T hT').trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)

/-- Weaken the majorant up to a constant: if `g ≤ c·g'` eventually then `EvBound f g → EvBound f g'`. -/
lemma mono_right' {f g g' : ℝ → ℝ} (h : EvBound f g) {c : ℝ} (hc : 0 < c)
    (hgg' : ∀ᶠ T in atTop, g T ≤ c * g' T) : EvBound f g' := by
  obtain ⟨C, hC, T₀, hT⟩ := h; obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hgg'
  exact ⟨C * c, mul_pos hC hc, max T₀ T₁, fun T hT' => (hT T (le_of_max_le_left hT')).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hT₁ T (le_of_max_le_right hT')) hC.le)⟩

/-- An eventual pointwise bound with an explicit constant gives an `EvBound`. -/
lemma of_eventually_le {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ T in atTop, |f T| ≤ c * g T) : EvBound f g :=
  let ⟨T₀, hT₀⟩ := eventually_atTop.mp h; ⟨c, hc, T₀, hT₀⟩

lemma eventually_le {f g : ℝ → ℝ} (h : EvBound f g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, |f T| ≤ C * g T :=
  let ⟨C, hC, T₀, hT⟩ := h; ⟨C, hC, eventually_atTop.mpr ⟨T₀, hT⟩⟩

lemma add {f₁ f₂ g : ℝ → ℝ} (h₁ : EvBound f₁ g) (h₂ : EvBound f₂ g) :
    EvBound (fun T => f₁ T + f₂ T) g := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁.eventually_le; obtain ⟨C₂, hC₂, h₂⟩ := h₂.eventually_le
  refine of_eventually_le (add_pos hC₁ hC₂) ?_
  filter_upwards [h₁, h₂] with T a b
  exact (abs_add_le _ _).trans (by linarith)

/-- Change `f` up to eventual pointwise domination. -/
lemma of_abs_le {f f' g : ℝ → ℝ} (h : EvBound f g) (h' : ∀ᶠ T in atTop, |f' T| ≤ |f T|) :
    EvBound f' g := by
  obtain ⟨C, hC, h⟩ := h.eventually_le
  exact of_eventually_le hC (by filter_upwards [h, h'] with T a b using b.trans a)

lemma congr_left {f f' g : ℝ → ℝ} (h : EvBound f g) (h' : ∀ᶠ T in atTop, f' T = f T) :
    EvBound f' g := h.of_abs_le (h'.mono fun T hT => by rw [hT])

lemma sub {f₁ f₂ g : ℝ → ℝ} (h₁ : EvBound f₁ g) (h₂ : EvBound f₂ g) :
    EvBound (fun T => f₁ T - f₂ T) g :=
  (h₁.add (h₂.of_abs_le (Eventually.of_forall fun _ => by rw [abs_neg]))).congr_left
    (Eventually.of_forall fun _ => sub_eq_add_neg _ _)

lemma const_mul {f g : ℝ → ℝ} (h : EvBound f g) (c : ℝ) :
    EvBound (fun T => c * f T) g := by
  obtain ⟨C, hC, h⟩ := h.eventually_le
  refine of_eventually_le (mul_pos (by positivity : (0:ℝ) < |c| + 1) hC) ?_
  filter_upwards [h] with T a
  rw [abs_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left a (abs_nonneg c)).trans (by nlinarith [(abs_nonneg _).trans a])

lemma zero {g : ℝ → ℝ} (hg : ∀ᶠ T in atTop, 0 ≤ g T) : EvBound (fun _ => 0) g :=
  of_eventually_le one_pos (hg.mono fun _ h => by simpa using h)

/-- Eventual bound `|f T| ≤ C * g T` with `g ≥ 0` eventually gives `EvBound f g` for any `C : ℝ`. -/
lemma of_eventually_le_nonneg {f g : ℝ → ℝ} (C : ℝ)
    (h : ∀ᶠ T in atTop, |f T| ≤ C * g T) (hg : ∀ᶠ T in atTop, 0 ≤ g T) : EvBound f g :=
  of_eventually_le (c := max C 1) (by positivity) <| by
    filter_upwards [h, hg] with T h1 h2 using h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2)

end EvBound

/-! ## §1.  The scalar parameters of `Defs.lean` -/

namespace PaperParams

lemma l_tendsto_atTop : Tendsto l atTop atTop := Assembly.tendsto_l_atTop

lemma ell1_eq (T : ℝ) : ell1 T = l T + (2 * Real.log 2 - 1) := by unfold ell1; ring

/-- `2 log 2 − 1 > 0`, so `ℓ₁ > l`. -/
lemma two_log_two_sub_one_pos : 0 < 2 * Real.log 2 - 1 := Assembly.c₀_pos

lemma l_lt_ell1 (T : ℝ) : l T < ell1 T := by
  rw [ell1_eq]; linarith [two_log_two_sub_one_pos]

variable (P : Params)

lemma X_pos (T : ℝ) : 0 < P.X T := Real.exp_pos _

/-- `X = (T/2π)^λ` for `T > 0`. -/
lemma X_eq_rpow {T : ℝ} (hT : 0 < T) : P.X T = (T / (2 * π)) ^ P.lam := by
  unfold Params.X Params.L l
  rw [Real.rpow_def_of_pos (div_pos hT (by positivity)), mul_comm]

lemma L_tendsto_atTop (hP : 0 < P.lam) : Tendsto P.L atTop atTop := Assembly.tendsto_L_atTop P hP

lemma log_l_tendsto_atTop : Tendsto (fun T => Real.log (l T)) atTop atTop :=
  Real.tendsto_log_atTop.comp l_tendsto_atTop

lemma eventually_l_ge (c : ℝ) : ∀ᶠ T in atTop, c ≤ l T := l_tendsto_atTop.eventually_ge_atTop c

lemma eventually_log_l_ge (c : ℝ) : ∀ᶠ T in atTop, c ≤ Real.log (l T) :=
  log_l_tendsto_atTop.eventually_ge_atTop c

lemma eventually_L_ge (hlam : 0 < P.lam) (c : ℝ) : ∀ᶠ T in atTop, c ≤ P.L T :=
  (L_tendsto_atTop P hlam).eventually_ge_atTop c

lemma l_le_ell1 (T : ℝ) : l T ≤ ell1 T := (l_lt_ell1 T).le

lemma eventually_ell1_le_two_l : ∀ᶠ T in atTop, ell1 T ≤ 2 * l T :=
  (eventually_l_ge 1).mono fun T h => by rw [ell1_eq]; linarith [Real.log_two_lt_d9]

/-- `L ≤ l` when `λ ≤ 1` and `l ≥ 0`. -/
lemma L_le_l (hlam1 : P.lam ≤ 1) {T : ℝ} (hl : 0 ≤ l T) : P.L T ≤ l T := by
  unfold Params.L; nlinarith

/-- `√X = (T/2π)^{λ/2}`. -/
lemma sqrt_X_eq {T : ℝ} (hT : 0 < T) : Real.sqrt (P.X T) = (T / (2 * π)) ^ (P.lam / 2) :=
  Assembly.sqrtX_eq P hT

/-- `√X ≤ T^{λ/2}` for `T > 0` (as `T/2π ≤ T`). -/
lemma sqrt_X_le_rpow (hlam : 0 < P.lam) {T : ℝ} (hT : 0 < T) :
    Real.sqrt (P.X T) ≤ T ^ (P.lam / 2) := by
  rw [sqrt_X_eq P hT]
  exact Real.rpow_le_rpow (by positivity) (div_le_self hT.le (by linarith [Real.pi_gt_three])) (by linarith)

/-- `X ≤ T` eventually (`λ ≤ 1`). -/
lemma eventually_X_le_T (_hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) : ∀ᶠ T in atTop, P.X T ≤ T :=
  (eventually_ge_atTop (2 * π)).mono fun _ hT => Assembly.X_le_T P hlam1 hT

lemma eventually_one_le_X (hlam : 0 < P.lam) : ∀ᶠ T in atTop, 1 ≤ P.X T :=
  (eventually_L_ge P hlam 0).mono fun _ hL => by simpa [Params.X] using Real.one_le_exp hL

lemma rpow_half_sub_one_mul {T : ℝ} (hT : 0 < T) (s : ℝ) : T ^ (s - 1) * T = T ^ s := by
  rw [Real.rpow_sub_one hT.ne', div_mul_cancel₀ _ hT.ne']

variable {P}

/-- each of the three summands of `𝓔_T` is eventually nonnegative -/
lemma calE_summands_nonneg (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, 0 ≤ P.w / P.L T ∧
      0 ≤ (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T) ∧ 0 ≤ T ^ (P.lam / 2 - 1) := by
  filter_upwards [(L_tendsto_atTop P hlam).eventually_ge_atTop 0,
    l_tendsto_atTop.eventually_ge_atTop 1, eventually_ge_atTop (0:ℝ)] with T hL hl hT
  refine ⟨div_nonneg hw hL, div_nonneg (mul_nonneg (add_nonneg (sq_nonneg _) (X_pos P T).le)
    (Real.log_nonneg hl)) (mul_nonneg hT (by linarith)), Real.rpow_nonneg hT _⟩

/-- `𝓔_T ≥ w / L` for `T` large. -/
lemma calE_ge_w_div_L (hlam : 0 < P.lam) (hw : 0 ≤ P.w) : ∀ᶠ T in atTop, P.w / P.L T ≤ P.calE T :=
  (calE_summands_nonneg hlam hw).mono fun _ ⟨_, h2, h3⟩ => by unfold Params.calE; linarith

/-- `𝓔_T ≥ T^{λ/2-1}` for `T` large. -/
lemma calE_ge_rpow (hlam : 0 < P.lam) (hw : 0 ≤ P.w) : ∀ᶠ T in atTop, T ^ (P.lam / 2 - 1) ≤ P.calE T :=
  (calE_summands_nonneg hlam hw).mono fun _ ⟨h1, h2, _⟩ => by unfold Params.calE; linarith

/-- `𝓔_T ≥ (l²+X) log l /(T l)` for `T` large. -/
lemma calE_ge_mid (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T) ≤ P.calE T :=
  (calE_summands_nonneg hlam hw).mono fun _ ⟨h1, _, h3⟩ => by unfold Params.calE; linarith

lemma calE_nonneg_eventually (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, 0 ≤ P.calE T := Assembly.eventually_calE_nonneg P hlam hw

/-- `𝓔_T → 0` as `T → ∞`, for every fixed `0 < λ ≤ 1` and `w` (the paper [thm:traces]). -/
theorem calE_tendsto_zero (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) (hw : 0 ≤ P.w) :
    Tendsto P.calE atTop (𝓝 0) := Assembly.calE_tendsto_zero P hlam hlam1 hw

end PaperParams

/-! ## §2.  Assembly of Theorem [thm:traces] from the §5 sub-results

All quantities are real functions of `T` at fixed `P = (ϱ, λ, w)`.  The hypotheses below are exactly
the conclusions of [prop:trace], [lem:ends], [eq:Msplit], [prop:mumu], [prop:PP], [prop:cross]
(the paper §5), [eq:muints] (from H-Γ), [eq:RvM] (H-RvM) and [eq:abdef] (Taper), each in the
explicit-constant form `EvBound`. -/

namespace PrimeSide

open PaperParams

/-- The real-valued functions of `T` entering [thm:traces].  Docstrings give the paper object. -/
structure Data (P : Params) where
  /-- `a := L⁻¹ ∫ φ²` [eq:abdef] -/
  aT : ℝ → ℝ
  /-- `b := L⁻¹ ∫ φ⁴` [eq:abdef] -/
  bT : ℝ → ℝ
  /-- `tr G̃` (prime-side expression, [eq:Gdef] second form, divided by `L`) -/
  trG : ℝ → ℝ
  /-- `tr G̃² = Σ_{k,l<d} G̃_{kl}²` -/
  trG2 : ℝ → ℝ
  /-- `N(T,2T)` -/
  Ncnt : ℝ → ℝ
  /-- `𝓜 := ∬_{I×I} Φ(τ−τ')² ν_X(τ) ν_X(τ') dτ dτ'` [lem:ends] -/
  Mtot : ℝ → ℝ
  /-- `𝓜[μ,μ]` -/
  Mmumu : ℝ → ℝ
  /-- `𝓜[P_X,P_X]` -/
  MPP : ℝ → ℝ
  /-- `𝓜[μ,P_X]` -/
  MmuP : ℝ → ℝ
  /-- `𝓜[μ,Π_X]` -/
  MmuPi : ℝ → ℝ
  /-- `𝓜[P_X,Π_X]` -/
  MPPi : ℝ → ℝ
  /-- `𝓜[Π_X,Π_X]` -/
  MPiPi : ℝ → ℝ
  /-- `∫_T^{2T} μ(τ)² dτ` -/
  intMu2 : ℝ → ℝ
  /-- `Σ_{n ≤ X} Λ(n)²/n · g(log n) = Σ_n a_n² g(y_n)` -/
  sumL2g : ℝ → ℝ

variable {P : Params} (D : Data P)

/-- Generic base hypotheses of the `[thm:traces]` assembly over an arbitrary density log `ell1f ≥ l`
and remainder scales `(errTrace, errEnds, errPP, errMuP, errPPi)` (extended by flat-top `FactsG`,
window-general `ThmD.FactsDG`, and `XiPrime.FactsXi`). -/
structure TraceFactsSpec (ell1f errTrace errEnds errPP errMuP errPPi : ℝ → ℝ) (D : Data P) : Prop where
  lam_pos : 0 < P.lam
  lam_le_one : P.lam ≤ 1
  one_le_w : 1 ≤ P.w
  /-- `l T ≤ ell1f T` eventually (`ell1` for `ζ`, `ell1q q` for `L(s, χ)`). -/
  ell1_ge : ∀ᶠ T in atTop, l T ≤ ell1f T
  /-- [eq:RvM] (H-RvM): `N(T,2T) = T ell1f/2π + O(l)`. -/
  rvm : EvBound (fun T => D.Ncnt T - T * ell1f T / (2 * π)) l
  /-- [eq:muints], second formula (from H-Γ): `∫_T^{2T} μ² = (T ell1f²/4π²)(1 + O(l⁻²))`. -/
  muints2 : EvBound (fun T => D.intMu2 T - T * ell1f T ^ 2 / (4 * π ^ 2))
      (fun T => T * ell1f T ^ 2 / (4 * π ^ 2) / l T ^ 2)
  /-- [prop:trace]: `tr G̃ = a L N(T,2T) + O(errTrace)`. -/
  prop_trace : EvBound (fun T => D.trG T - D.aT T * P.L T * D.Ncnt T) errTrace
  /-- [lem:ends]: `tr G̃² = 𝓜 + O(errEnds)`. -/
  lem_ends : EvBound (fun T => D.trG2 T - D.Mtot T) errEnds
  /-- [eq:Msplit]: bilinear expansion of `𝓜 = 𝓜[ν_X, ν_X]`. -/
  Msplit : ∀ᶠ T in atTop, D.Mtot T =
      D.Mmumu T + D.MPP T + 2 * D.MmuP T + 2 * D.MmuPi T + 2 * D.MPPi T + D.MPiPi T
  /-- [prop:mumu], first form: `𝓜[μ,μ] = 2π b L ∫_T^{2T} μ² + O(l² log L)`. -/
  prop_mumu : EvBound (fun T => D.Mmumu T - 2 * π * D.bT T * P.L T * D.intMu2 T)
      (fun T => l T ^ 2 * Real.log (P.L T))
  /-- [prop:PP], first form: `𝓜[P_X,P_X] = (T/π) Σ a_n² g(log n) + O(errPP)`. -/
  prop_PP : EvBound (fun T => D.MPP T - T / π * D.sumL2g T) errPP
  /-- [prop:cross]: `𝓜[μ,P_X] ≪ errMuP`. -/
  cross_muP : EvBound D.MmuP errMuP
  /-- [prop:cross]: `𝓜[μ,Π_X] ≪ l L √X`. -/
  cross_muPi : EvBound D.MmuPi (fun T => l T * P.L T * Real.sqrt (P.X T))
  /-- [prop:cross]: `𝓜[P_X,Π_X] ≪ errPPi`. -/
  cross_PPi : EvBound D.MPPi errPPi
  /-- [prop:cross]: `𝓜[Π_X,Π_X] ≪ L X / T`. -/
  cross_PiPi : EvBound D.MPiPi (fun T => P.L T * P.X T / T)

/-- Standard-error base hypotheses of `[thm:traces]` for `ζ` and `L(s, χ)`. -/
abbrev TraceFactsBase (ell1f : ℝ → ℝ) (D : Data P) : Prop :=
  TraceFactsSpec ell1f
    (fun T => P.L T * Real.sqrt (P.X T))
    (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T))
    (fun T => P.L T ^ 2 * P.X T)
    (fun T => l T * Real.sqrt (P.X T))
    (fun T => P.L T * P.X T) D

/-- Flat-top `[thm:traces]` hypotheses over an arbitrary density log `ell1f ≥ l`
(instantiated at `ell1` for `ζ` and `ell1q q` for `L(s, χ)`). -/
structure FactsG (ell1f : ℝ → ℝ) (D : Data P) : Prop extends toTraceFactsBase : TraceFactsBase ell1f D where
  /-- [eq:abdef]: `1 − 2w/L ≤ b ≤ a ≤ 1`. -/
  abdef : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ D.bT T ∧ D.bT T ≤ D.aT T ∧ D.aT T ≤ 1
  /-- [prop:PP] sandwich lower half: `Σ a_n² g(y_n) ≥ (L−2w)³/6 − O(L²)`. -/
  sum_lower : EvBound (fun T => min (D.sumL2g T - (P.L T - 2 * P.w) ^ 3 / 6) 0)
      (fun T => P.L T ^ 2)
  /-- sandwich upper half: `Σ a_n² g(y_n) ≤ L³/6 + O(L²)`. -/
  sum_upper : EvBound (fun T => max (D.sumL2g T - P.L T ^ 3 / 6) 0) (fun T => P.L T ^ 2)

/-- The `ζ`-instance of `FactsG` (`ell1f = ell1`). -/
abbrev Facts (D : Data P) : Prop := FactsG ell1 D

/-- Shared `muints2` `EvBound` builder from `GammaFacts.int_mu_sq` / `GammaFactsChi.int_mu_sq`. -/
lemma muints2_evBound {intMu2 ell1f : ℝ → ℝ}
    (h : ∃ C T₁ : ℝ, ∀ T : ℝ, T₁ ≤ T →
      |intMu2 T - T * ell1f T ^ 2 / (4 * π ^ 2)| ≤ C * (T * ell1f T ^ 2 / (4 * π ^ 2)) / l T ^ 2) :
    EvBound (fun T => intMu2 T - T * ell1f T ^ 2 / (4 * π ^ 2))
      (fun T => T * ell1f T ^ 2 / (4 * π ^ 2) / l T ^ 2) := by
  obtain ⟨C, T₁, hC⟩ := h
  refine ⟨max C 1, by positivity, max T₁ 0, fun T hT => (hC T ((le_max_left _ _).trans hT)).trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _)
    (div_nonneg (div_nonneg (mul_nonneg ((le_max_right _ _).trans hT) (sq_nonneg _)) (by positivity)) (sq_nonneg _))

/-- From `N − Tℓ/(2π) = O(l)` and `l ≤ ℓ` eventually: `T l/(4π) ≤ N`. -/
lemma Ncnt_lower_of {Ncnt ℓ : ℝ → ℝ}
    (hrvm : EvBound (fun T => Ncnt T - T * ℓ T / (2 * π)) l)
    (hℓ : ∀ᶠ T in atTop, l T ≤ ℓ T) :
    ∀ᶠ T in atTop, T * l T / (4 * π) ≤ Ncnt T := by
  obtain ⟨A, hA, hN⟩ := hrvm.eventually_le
  filter_upwards [hN, eventually_ge_atTop (4 * π * A), eventually_l_ge 0, hℓ] with T hN hTA hl hle
  have hπ := Real.pi_pos
  have h3 : T * l T / (2 * π) ≤ T * ℓ T / (2 * π) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (by nlinarith)) (by positivity)
  have h5 : A * l T ≤ T * l T / (4 * π) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith [(abs_le.mp hN).1, show T * l T / (4 * π) = T * l T / (2 * π) - T * l T / (4 * π) by ring]

/-- From `T l/(4π) ≤ N` eventually: `T ≤ 4π N`. -/
lemma T_le_Ncnt_of {Ncnt : ℝ → ℝ} (hN : ∀ᶠ T in atTop, T * l T / (4 * π) ≤ Ncnt T) :
    ∀ᶠ T in atTop, T ≤ 4 * π * Ncnt T := by
  filter_upwards [hN, eventually_l_ge 1, eventually_ge_atTop 0] with T hN hl hT
  have hπ := Real.pi_pos; rw [div_le_iff₀ (by positivity)] at hN; nlinarith

/-- From `T l/(4π) ≤ N` eventually: `0 < N`. -/
lemma Ncnt_pos_of {Ncnt : ℝ → ℝ} (hN : ∀ᶠ T in atTop, T * l T / (4 * π) ≤ Ncnt T) :
    ∀ᶠ T in atTop, 0 < Ncnt T := by
  filter_upwards [hN, eventually_l_ge 1, eventually_ge_atTop 1] with T hN hl hT
  exact lt_of_lt_of_le (by have hπ := Real.pi_pos; positivity) hN

/-- Common height regime: `T,l,log l,L,X ≥ 1`, `L ≤ l`, `X ≤ T`. -/
lemma regime_of (P : Params) (hlam : 0 < P.lam) (hle : P.lam ≤ 1) :
    ∀ᶠ T in atTop, 1 ≤ T ∧ 1 ≤ l T ∧ 1 ≤ Real.log (l T) ∧ 1 ≤ P.L T ∧ 1 ≤ P.X T ∧
      P.L T ≤ l T ∧ P.X T ≤ T := by
  filter_upwards [eventually_ge_atTop 1, eventually_l_ge 1, eventually_log_l_ge 1,
    eventually_L_ge P hlam 1, eventually_one_le_X P hlam, eventually_X_le_T P hlam hle]
    with T h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, L_le_l P hle (by linarith), h6⟩

/-! ### The assembly -/

section assemblyBase
variable {ell1f errTrace errEnds errPP errMuP errPPi : ℝ → ℝ} {D : Data P}
variable (h : TraceFactsSpec ell1f errTrace errEnds errPP errMuP errPPi D)
include h

/-- From [eq:RvM]: eventually `T l /(4π) ≤ N(T,2T)` (and hence `N > 0`). -/
lemma TraceFactsSpec.Ncnt_lower : ∀ᶠ T in atTop, T * l T / (4 * π) ≤ D.Ncnt T :=
  Ncnt_lower_of h.rvm h.ell1_ge

/-- eventually `T ≤ 4π N(T,2T)`. -/
lemma TraceFactsSpec.T_le_Ncnt : ∀ᶠ T in atTop, T ≤ 4 * π * D.Ncnt T :=
  T_le_Ncnt_of h.Ncnt_lower

lemma TraceFactsSpec.Ncnt_pos : ∀ᶠ T in atTop, 0 < D.Ncnt T :=
  Ncnt_pos_of h.Ncnt_lower

/-- The common regime `T ≥ 1, l ≥ 1, log l ≥ 1, L ≥ 1, X ≥ 1, L ≤ l, X ≤ T` (eventually). -/
lemma TraceFactsSpec.regime : ∀ᶠ T in atTop, 1 ≤ T ∧ 1 ≤ l T ∧ 1 ≤ Real.log (l T) ∧ 1 ≤ P.L T ∧
    1 ≤ P.X T ∧ P.L T ≤ l T ∧ P.X T ≤ T :=
  regime_of P h.lam_pos h.lam_le_one

/-- Generic combination of the bilinear `Msplit` remainders into `O(errEnds)`. -/
theorem TraceFactsSpec.tr2_first_of
    (dom : ∀ᶠ T in atTop,
      l T ^ 2 * Real.log (P.L T) ≤ 1 * errEnds T ∧
      errPP T ≤ 1 * errEnds T ∧
      errMuP T ≤ 1 * errEnds T ∧
      l T * P.L T * Real.sqrt (P.X T) ≤ 1 * errEnds T ∧
      errPPi T ≤ 1 * errEnds T ∧
      P.L T * P.X T / T ≤ 1 * errEnds T) :
    EvBound (fun T => D.trG2 T - (2 * π * D.bT T * P.L T * D.intMu2 T + T / π * D.sumL2g T))
      errEnds :=
  (h.lem_ends.add ((h.prop_mumu.mono_right' one_pos (dom.mono fun _ h => h.1)).add
    ((h.prop_PP.mono_right' one_pos (dom.mono fun _ h => h.2.1)).add
      ((((h.cross_muP.mono_right' one_pos (dom.mono fun _ h => h.2.2.1)).const_mul 2).add
        ((h.cross_muPi.mono_right' one_pos (dom.mono fun _ h => h.2.2.2.1)).const_mul 2)).add
        (((h.cross_PPi.mono_right' one_pos (dom.mono fun _ h => h.2.2.2.2.1)).const_mul 2).add
          (h.cross_PiPi.mono_right' one_pos (dom.mono fun _ h => h.2.2.2.2.2))))))).congr_left
    (h.Msplit.mono fun _ hM => by rw [hM]; ring)

end assemblyBase

/-- Shared 6-way dominance helper for `tr2_first` (used in `PrimeSideB` and `XiPrime/PrimeSide/Traces`). -/
lemma tr2_dom_of {T lT L X errPP errMuP errPPi R : ℝ}
    (hT : 1 ≤ T) (hl : 1 ≤ lT) (hL : 1 ≤ L) (hX : 1 ≤ X) (hLl : L ≤ lT)
    (h1 : lT ^ 2 * Real.log lT ≤ R) (h2 : L * lT * X ≤ R)
    (hPP : errPP ≤ R) (hMuP : errMuP ≤ R) (hPPi : errPPi ≤ R) :
    lT ^ 2 * Real.log L ≤ 1 * R ∧ errPP ≤ 1 * R ∧ errMuP ≤ 1 * R ∧
      lT * L * Real.sqrt X ≤ 1 * R ∧ errPPi ≤ 1 * R ∧ L * X / T ≤ 1 * R := by
  have hsX : Real.sqrt X ≤ X := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  rw [one_mul]
  exact ⟨(mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hLl) (sq_nonneg _)).trans h1, hPP, hMuP,
    ((by gcongr : lT * L * Real.sqrt X ≤ lT * L * X).trans_eq (by ring)).trans h2, hPPi,
    ((div_le_self (by positivity) hT).trans (by rw [show L * X = L * 1 * X by ring]; gcongr)).trans h2⟩

/-- [eq:tr2], first form (shared by flat-top `FactsG` and window-general `ThmD.FactsDG`):
  `tr G̃² = 2π b L ∫_T^{2T} μ² + (T/π) Σ a_n² g(log n) + O(L l log l (l²+X))`. -/
theorem TraceFactsSpec.tr2_first {ell1f : ℝ → ℝ} {D : Data P} (h : TraceFactsBase ell1f D) :
    EvBound
      (fun T => D.trG2 T - (2 * π * D.bT T * P.L T * D.intMu2 T + T / π * D.sumL2g T))
      (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)) := by
  refine h.tr2_first_of ?_
  filter_upwards [h.regime] with T ⟨hT, hl, hlog, hL, hX, hLl, _⟩
  have hsX : Real.sqrt (P.X T) ≤ P.X T := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have h2 : P.L T * l T * P.X T ≤ P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T) := by
    rw [show P.L T * l T * P.X T = P.L T * l T * 1 * (0 + P.X T) by ring]; gcongr; nlinarith
  exact tr2_dom_of hT hl hL hX hLl
    (by rw [show l T ^ 2 * Real.log (l T) = 1 * l T * Real.log (l T) * l T by ring]; gcongr; nlinarith)
    h2 (le_trans (by nlinarith [mul_nonneg (show 0 ≤ P.L T * P.X T by positivity) (sub_nonneg.2 hLl)]) h2)
    (le_trans (by rw [show l T * Real.sqrt (P.X T) = 1 * l T * Real.sqrt (P.X T) by ring]; gcongr) h2)
    (le_trans (by nlinarith [mul_nonneg (show 0 ≤ P.L T * P.X T by positivity) (show 0 ≤ l T - 1 by linarith)]) h2)

section assembly
variable {ell1f : ℝ → ℝ} {D} (h : FactsG ell1f D)
include h

/-- [eq:tr1], first equality — this is [prop:trace] verbatim. -/
theorem tr1 : EvBound (fun T => D.trG T - D.aT T * P.L T * D.Ncnt T)
    (fun T => P.L T * Real.sqrt (P.X T)) := h.prop_trace

omit h in
/-- Generic pointwise core behind `[eq:tr2]` and `[eq:ratio-general]`: given `κ > 0` with
`T L ℓ²/(2πκ) ≤ M₂`, bounds `|G2 − (b·TLℓ²/(2π) + T/π·S0)|` by `(2πκ CR + κ Cμ + 2κ CS)·E·M₂`. -/
lemma tr2_pointwise_of (T L ℓ lT X E S S0 I2 b M₂ G2 w κ CR Cμ CS : ℝ)
    (hT : 1 ≤ T) (hL : 1 ≤ L) (hl : 1 ≤ lT) (hlog : 1 ≤ Real.log lT) (hX : 1 ≤ X)
    (hℓl : lT ≤ ℓ) (hLl : L ≤ lT) (hw : 1 ≤ w) (hκ : 0 < κ) (hb0 : 0 ≤ b) (hble1 : b ≤ 1)
    (hMa : T * L * ℓ ^ 2 / (2 * π * κ) ≤ M₂)
    (hE0 : 0 ≤ E) (hEw : w / L ≤ E) (hEmid : (lT ^ 2 + X) * Real.log lT / (T * lT) ≤ E)
    (hCR : 0 ≤ CR) (hCμ : 0 ≤ Cμ) (hCS : 0 ≤ CS)
    (hR : |G2 - (2 * π * b * L * I2 + T / π * S)| ≤ CR * (L * lT * Real.log lT * (lT ^ 2 + X)))
    (hμ : |I2 - T * ℓ ^ 2 / (4 * π ^ 2)| ≤ Cμ * (T * ℓ ^ 2 / (4 * π ^ 2) / lT ^ 2))
    (hS : |S - S0| ≤ CS * L ^ 2) :
    |G2 - (b * (T * L * ℓ ^ 2 / (2 * π)) + T / π * S0)|
      ≤ (2 * π * κ * CR + κ * Cμ + 2 * κ * CS) * (E * M₂) := by
  have hπ := Real.pi_pos; have hT0 : 0 < T := (by linarith); have hL0 : 0 < L := (by linarith)
  have hl0 : 0 < lT := (by linarith); have hℓ0 : 0 < ℓ := (by linarith)
  have hlog0 : 0 ≤ Real.log lT := (by linarith); have hX0 : 0 ≤ X := (by linarith)
  have hM0 : 0 ≤ M₂ := le_trans (by positivity) hMa
  have hE_L : 1 / L ≤ E := le_trans (by gcongr) hEw
  have hE_l2 : 1 / lT ^ 2 ≤ E := le_trans (by rw [div_le_div_iff₀ (by positivity) hL0]; nlinarith) hE_L
  have hA : L * lT * Real.log lT * (lT ^ 2 + X) ≤ 2 * π * κ * (E * M₂) := by
    have h3 : L * lT * Real.log lT * (lT ^ 2 + X) ≤ L * Real.log lT * (lT ^ 2 + X) * ℓ ^ 2 / lT := by
      rw [le_div_iff₀ hl0, show L * lT * Real.log lT * (lT ^ 2 + X) * lT
        = L * Real.log lT * (lT ^ 2 + X) * lT ^ 2 by ring]
      gcongr
    refine h3.trans ((le_of_eq (show L * Real.log lT * (lT ^ 2 + X) * ℓ ^ 2 / lT
      = 2 * π * κ * ((lT ^ 2 + X) * Real.log lT / (T * lT) * (T * L * ℓ ^ 2 / (2 * π * κ))) by field_simp)).trans ?_)
    exact mul_le_mul_of_nonneg_left (mul_le_mul hEmid hMa (by positivity) hE0) (by positivity)
  have hB1 : |2 * π * b * L * (I2 - T * ℓ ^ 2 / (4 * π ^ 2))| ≤ κ * Cμ * (E * M₂) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π * b * L)]
    exact ((by gcongr : _ ≤ 2 * π * 1 * L * (Cμ * (T * ℓ ^ 2 / (4 * π ^ 2) / lT ^ 2))).trans_eq
      (by field_simp; ring : _ = κ * Cμ * ((1 / lT ^ 2) * (T * L * ℓ ^ 2 / (2 * π * κ))))).trans (by gcongr)
  have hB3 : |T / π * (S - S0)| ≤ 2 * κ * CS * (E * M₂) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ T / π)]
    have hLℓ2 : L / ℓ ^ 2 ≤ 1 / L := by rw [div_le_div_iff₀ (by positivity) hL0]; nlinarith [le_trans hLl hℓl]
    exact (((by gcongr : _ ≤ T / π * (CS * L ^ 2)).trans_eq
      (by field_simp : _ = 2 * κ * CS * ((L / ℓ ^ 2) * (T * L * ℓ ^ 2 / (2 * π * κ))))).trans
      (by gcongr : _ ≤ 2 * κ * CS * ((1 / L) * M₂))).trans (by gcongr)
  calc |G2 - (b * (T * L * ℓ ^ 2 / (2 * π)) + T / π * S0)|
      ≤ |G2 - (2 * π * b * L * I2 + T / π * S)|
        + |2 * π * b * L * (I2 - T * ℓ ^ 2 / (4 * π ^ 2)) + T / π * (S - S0)| := by
        rw [← show (2 * π * b * L * I2 + T / π * S) - (b * (T * L * ℓ ^ 2 / (2 * π)) + T / π * S0)
          = 2 * π * b * L * (I2 - T * ℓ ^ 2 / (4 * π ^ 2)) + T / π * (S - S0) by field_simp; ring]; exact abs_sub_le _ _ _
    _ ≤ CR * (2 * π * κ * (E * M₂)) + (κ * Cμ * (E * M₂) + 2 * κ * CS * (E * M₂)) :=
        add_le_add (hR.trans (by gcongr)) ((abs_add_le _ _).trans (add_le_add hB1 hB3))
    _ = (2 * π * κ * CR + κ * Cμ + 2 * κ * CS) * (E * M₂) := by ring

omit h in
/-- The pointwise inequality behind [eq:tr2] (second form), with every quantity a real variable:
all analytic content is in the hypotheses, and the constants `ℓ₁² + L²/3` are checked here. -/
lemma tr2_pointwise (T L ℓ lT X E S I2 b G2 w CR Cμ Cu Cl : ℝ)
    (hT : 1 ≤ T) (hL : 1 ≤ L) (hl : 1 ≤ lT) (hlog : 1 ≤ Real.log lT) (hX : 1 ≤ X)
    (hℓl : lT ≤ ℓ) (hLl : L ≤ lT) (hw : 1 ≤ w) (hL2w : 2 * w ≤ L) (hb1 : 1 - 2 * w / L ≤ b) (hble1 : b ≤ 1)
    (hE0 : 0 ≤ E) (hEw : w / L ≤ E) (hEmid : (lT ^ 2 + X) * Real.log lT / (T * lT) ≤ E)
    (hCR : 0 ≤ CR) (hCμ : 0 ≤ Cμ) (hCu : 0 ≤ Cu) (hCl : 0 ≤ Cl)
    (hR : |G2 - (2 * π * b * L * I2 + T / π * S)| ≤ CR * (L * lT * Real.log lT * (lT ^ 2 + X)))
    (hμ : |I2 - T * ℓ ^ 2 / (4 * π ^ 2)| ≤ Cμ * (T * ℓ ^ 2 / (4 * π ^ 2) / lT ^ 2))
    (hSup : S - L ^ 3 / 6 ≤ Cu * L ^ 2) (hSlo : -(Cl * L ^ 2) ≤ S - (L - 2 * w) ^ 3 / 6) :
    |G2 - T * L / (2 * π) * (ℓ ^ 2 + L ^ 2 / 3)|
      ≤ (2 * π * CR + Cμ + 2 + 6 * (Cu + Cl + 2 * w)) * (E * (T * L / (2 * π) * (ℓ ^ 2 + L ^ 2 / 3))) := by
  have hπ := Real.pi_pos; have hT0 : 0 < T := (by linarith); have hL0 : 0 < L := (by linarith)
  have hw0 : 0 ≤ w := by linarith
  have hb0 : 0 ≤ b := by linarith [(div_le_one hL0).mpr hL2w, hb1]
  set M₂ := T * L / (2 * π) * (ℓ ^ 2 + L ^ 2 / 3)
  have hMa : T * L * ℓ ^ 2 / (2 * π * 1) ≤ M₂ := by
    dsimp [M₂]; rw [mul_one]
    linarith [show T * L / (2 * π) * (ℓ ^ 2 + L ^ 2 / 3) = T * L * ℓ ^ 2 / (2 * π) + T * L ^ 3 / (6 * π) by ring,
      show 0 ≤ T * L ^ 3 / (6 * π) by positivity]
  have hM0 : 0 ≤ M₂ := le_trans (by positivity) hMa
  have hS : |S - L ^ 3 / 6| ≤ (Cu + Cl + 2 * w) * L ^ 2 := by
    have h2 : -(2 * w * L ^ 2) ≤ (L - 2 * w) ^ 3 / 6 - L ^ 3 / 6 := by
      have hsq : (2 * w) * (2 * w) ≤ L * L := mul_le_mul hL2w hL2w (by linarith) hL0.le
      nlinarith only [show (L - 2 * w) ^ 3 / 6 - L ^ 3 / 6 + 2 * w * L ^ 2
        = w * (L ^ 2 - (4 / 3) * w ^ 2 + 2 * w * L) by ring,
        mul_nonneg hw0 (by linarith only [hsq, mul_nonneg hw0 hL0.le, sq_nonneg w] :
          0 ≤ L ^ 2 - (4 / 3) * w ^ 2 + 2 * w * L)]
    exact abs_le.mpr ⟨by linarith only [h2, hSlo, mul_nonneg hCu (sq_nonneg L)],
      by linarith only [hSup, mul_nonneg hCl (sq_nonneg L), mul_nonneg hw0 (sq_nonneg L)]⟩
  have hcore := tr2_pointwise_of T L ℓ lT X E S (L ^ 3 / 6) I2 b M₂ G2 w 1 CR Cμ (Cu + Cl + 2 * w)
    hT hL hl hlog hX hℓl hLl hw one_pos hb0 hble1 hMa hE0 hEw hEmid hCR hCμ (by positivity) hR hμ hS
  have hB2 : |(b - 1) * (T * L * ℓ ^ 2 / (2 * π))| ≤ 2 * (E * M₂) := by
    rw [abs_mul, abs_of_nonpos (by linarith only [hble1]), abs_of_nonneg (by positivity)]
    exact ((mul_le_mul (by linarith only [hb1]) (by simpa using hMa) (by positivity) (by positivity)).trans_eq
      (by ring : (2 * w / L) * M₂ = 2 * ((w / L) * M₂))).trans (by gcongr)
  calc |G2 - M₂|
      ≤ |G2 - (b * (T * L * ℓ ^ 2 / (2 * π)) + T / π * (L ^ 3 / 6))|
        + |(b - 1) * (T * L * ℓ ^ 2 / (2 * π))| := by
        rw [← show (b * (T * L * ℓ ^ 2 / (2 * π)) + T / π * (L ^ 3 / 6)) - M₂
          = (b - 1) * (T * L * ℓ ^ 2 / (2 * π)) by dsimp [M₂]; ring]; exact abs_sub_le _ _ _
    _ ≤ (2 * π * 1 * CR + 1 * Cμ + 2 * 1 * (Cu + Cl + 2 * w)) * (E * M₂) + 2 * (E * M₂) := add_le_add hcore hB2
    _ ≤ (2 * π * CR + Cμ + 2 + 6 * (Cu + Cl + 2 * w)) * (E * M₂) := by nlinarith [mul_nonneg hE0 hM0]

omit h in
/-- Generic `[eq:tr2]` second-form assembly over an arbitrary density-log `ℓ ≥ l`. -/
theorem tr2_of (P : Params) {ℓ bT trG2 intMu2 sumL2g : ℝ → ℝ}
    (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) (hw1 : 1 ≤ P.w)
    (hℓ : ∀ᶠ T in atTop, l T ≤ ℓ T)
    (hab : ∀ᶠ T in atTop, 1 - 2 * P.w / P.L T ≤ bT T ∧ bT T ≤ 1)
    (hR : EvBound (fun T => trG2 T - (2 * π * bT T * P.L T * intMu2 T + T / π * sumL2g T))
        (fun T => P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T)))
    (hμ : EvBound (fun T => intMu2 T - T * ℓ T ^ 2 / (4 * π ^ 2))
        (fun T => T * ℓ T ^ 2 / (4 * π ^ 2) / l T ^ 2))
    (hSup : EvBound (fun T => max (sumL2g T - P.L T ^ 3 / 6) 0) (fun T => P.L T ^ 2))
    (hSlo : EvBound (fun T => min (sumL2g T - (P.L T - 2 * P.w) ^ 3 / 6) 0) (fun T => P.L T ^ 2)) :
    EvBound (fun T => trG2 T - T * P.L T / (2 * π) * (ℓ T ^ 2 + P.L T ^ 2 / 3))
      (fun T => P.calE T * (T * P.L T / (2 * π) * (ℓ T ^ 2 + P.L T ^ 2 / 3))) := by
  have hw : 0 ≤ P.w := by linarith
  obtain ⟨CR, hCR, hR⟩ := hR.eventually_le; obtain ⟨Cμ, hCμ, hμ⟩ := hμ.eventually_le
  obtain ⟨Cu, hCu, hu⟩ := hSup.eventually_le; obtain ⟨Cl, hCl, hlo⟩ := hSlo.eventually_le
  refine EvBound.of_eventually_le
    (c := 2 * π * CR + Cμ + 2 + 6 * (Cu + Cl + 2 * P.w)) (by positivity) ?_
  filter_upwards [hR, hμ, hu, hlo, hab, hℓ, regime_of P hlam hlam1, calE_ge_w_div_L hlam hw,
    calE_ge_mid hlam hw, calE_nonneg_eventually hlam hw, eventually_L_ge P hlam (2 * P.w)]
    with T hR hμ hu hlo ⟨hb1, hble1⟩ hle ⟨hT, hl, hlog, hL, hX, hLl, _⟩ hEw hEmid hE0 hL2w
  exact tr2_pointwise T (P.L T) (ℓ T) (l T) (P.X T) (P.calE T) (sumL2g T) (intMu2 T)
    (bT T) (trG2 T) P.w CR Cμ Cu Cl hT hL hl hlog hX hle hLl hw1 hL2w hb1 hble1
    hE0 hEw hEmid hCR.le hCμ.le hCu.le hCl.le hR hμ
    ((le_max_left _ _).trans (by rwa [abs_of_nonneg (le_max_right _ _)] at hu))
    ((abs_le.mp hlo).1.trans (min_le_left _ _))

/-- [eq:tr2], second form over an arbitrary density log `ell1f ≥ l`. -/
theorem tr2 : EvBound (fun T => D.trG2 T - T * P.L T / (2 * π) * (ell1f T ^ 2 + P.L T ^ 2 / 3))
    (fun T => P.calE T * (T * P.L T / (2 * π) * (ell1f T ^ 2 + P.L T ^ 2 / 3))) :=
  tr2_of P h.lam_pos h.lam_le_one h.one_le_w h.ell1_ge
    (h.abdef.mono fun _ ⟨hb1, hba, ha1⟩ => ⟨hb1, hba.trans ha1⟩)
    h.toTraceFactsBase.tr2_first h.muints2 h.sum_upper h.sum_lower

omit h in
/-- Generic pointwise inequality behind `[eq:ratio]` and `[eq:ratio-general]`: given any positive
`cR`, `M₂`, `aa` satisfying the key identity `cR * M₂ = (aa * L)² * (Tℓ/(2π))`, controls
`|G²/G2 − cR·N| ≤ 2(2πA + 5C₁ + C₂)·E·(cR·N)`. -/
lemma ratio_pointwise_of (T L ℓ lT E N G G2 M₂ aa cR A C₁ C₂ : ℝ)
    (hT : 1 ≤ T) (hL : 0 < L) (hℓ1 : 1 ≤ ℓ) (hℓl : lT ≤ ℓ) (hN0 : 0 < N) (hE0 : 0 ≤ E)
    (hET : 1 / T ≤ E) (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (ha0 : 0 < aa) (hM0 : 0 < M₂) (hcR0 : 0 < cR)
    (hs1 : C₁ * E ≤ 1 / 2) (hs2 : C₂ * E ≤ 1 / 2) (hTA : 2 * π * A ≤ T)
    (hkey : cR * M₂ = (aa * L) ^ 2 * (T * ℓ / (2 * π)))
    (h1 : |G - aa * L * N| ≤ C₁ * (E * (aa * L * N)))
    (h2 : |G2 - M₂| ≤ C₂ * (E * M₂))
    (hN : |N - T * ℓ / (2 * π)| ≤ A * lT) :
    |G ^ 2 / G2 - cR * N| ≤ 2 * (2 * π * A + 5 * C₁ + C₂) * (E * (cR * N)) := by
  have hπ := Real.pi_pos; have hT0 : 0 < T := (by linarith); have hℓ0 : 0 < ℓ := (by linarith)
  set Φ₀ := cR * N; have hΦ0 : 0 < Φ₀ := mul_pos hcR0 hN0
  have key : Φ₀ * M₂ = (aa * L) ^ 2 * N * (T * ℓ / (2 * π)) := by dsimp [Φ₀]; linear_combination N * hkey
  set α := G - aa * L * N; set bb := G2 - M₂; set δ := N - T * ℓ / (2 * π)
  have hG2low : M₂ / 2 ≤ G2 := by
    have hx2 : C₂ * (E * M₂) ≤ 1 / 2 * M₂ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs2 hM0.le
    linarith only [(abs_le.mp h2).1, hx2]
  have hG2pos : 0 < G2 := lt_of_lt_of_le (by positivity) hG2low
  have hLN0 : 0 ≤ aa * L * N := by positivity
  have hLN2 : (aa * L * N) ^ 2 ≤ 2 * (Φ₀ * M₂) := by
    have hd : A * ℓ ≤ T * ℓ / (2 * π) := by rw [le_div_iff₀ (by positivity)]; nlinarith only [hTA, hℓ0, hA]
    have hNup2 : N ≤ 2 * (T * ℓ / (2 * π)) := by nlinarith only [(abs_le.mp hN).2, hℓl, hA, hd]
    rw [key, show (aa * L * N) ^ 2 = (aa * L) ^ 2 * N * N by ring]
    nlinarith [mul_le_mul_of_nonneg_left hNup2 (show 0 ≤ (aa * L) ^ 2 * N by positivity)]
  have t1 : |(aa * L) ^ 2 * N * δ| ≤ 2 * π * A * (E * (Φ₀ * M₂)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (aa * L) ^ 2 * N)]
    exact ((mul_le_mul_of_nonneg_left (hN.trans (mul_le_mul_of_nonneg_left hℓl hA)) (by positivity)).trans_eq
      (show _ = 2 * π * A * ((1 / T) * (Φ₀ * M₂)) by rw [key]; field_simp)).trans (by gcongr)
  have t2 : |2 * (aa * L * N) * α| ≤ 4 * C₁ * (E * (Φ₀ * M₂)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (aa * L * N))]
    exact (((by gcongr : _ ≤ 2 * (aa * L * N) * (C₁ * (E * (aa * L * N)))).trans_eq (by ring)).trans
      (by gcongr : 2 * C₁ * E * (aa * L * N) ^ 2 ≤ 2 * C₁ * E * (2 * (Φ₀ * M₂)))).trans_eq (by ring)
  have t3 : |α ^ 2| ≤ C₁ * (E * (Φ₀ * M₂)) := by
    rw [abs_pow]
    exact (((by gcongr : |α| ^ 2 ≤ (C₁ * (E * (aa * L * N))) ^ 2).trans_eq (by ring)).trans
      (by gcongr : (C₁ * E) * (C₁ * E) * (aa * L * N) ^ 2 ≤ (C₁ * E) * (1 / 2) * (2 * (Φ₀ * M₂)))).trans_eq (by ring)
  have t4 : |Φ₀ * bb| ≤ C₂ * (E * (Φ₀ * M₂)) := by
    rw [abs_mul, abs_of_pos hΦ0]; exact (mul_le_mul_of_nonneg_left h2 hΦ0.le).trans_eq (by ring)
  have hnum : |G ^ 2 - Φ₀ * G2| ≤ (2 * π * A + 5 * C₁ + C₂) * (E * (Φ₀ * M₂)) := by
    rw [show G ^ 2 - Φ₀ * G2 = (aa * L) ^ 2 * N * δ + 2 * (aa * L * N) * α + α ^ 2 - Φ₀ * bb by
      dsimp only [α, bb, δ]; linear_combination (-1 : ℝ) * key]
    linarith only [abs_sub ((aa * L) ^ 2 * N * δ + 2 * (aa * L * N) * α + α ^ 2) (Φ₀ * bb),
      abs_add_three ((aa * L) ^ 2 * N * δ) (2 * (aa * L * N) * α) (α ^ 2), t1, t2, t3, t4]
  rw [show G ^ 2 / G2 - Φ₀ = (G ^ 2 - Φ₀ * G2) / G2 by field_simp, abs_div, abs_of_pos hG2pos, div_le_iff₀ hG2pos]
  exact hnum.trans ((le_of_eq (by ring)).trans (by gcongr : 2 * (2 * π * A + 5 * C₁ + C₂) * (E * Φ₀) * (M₂ / 2) ≤ _))

/-- **Theorem [thm:traces]** assembled over an arbitrary density log `ell1f ≥ l`
(shared by `ζ` and `L(s, χ)`). -/
theorem tracesBoundsG_of_factsG :
    TracesBoundsG P P.calE D.aT D.trG D.trG2
      (fun T => T * P.L T / (2 * π) * (ell1f T ^ 2 + P.L T ^ 2 / 3)) ell1f D.Ncnt where
  tr1 := tr1 h
  tr2 := tr2 h

end assembly

/-- **Theorem [thm:traces]** for `ζ` (`ell1f = ell1`). -/
theorem tracesBounds_of_facts {D : Data P} (h : Facts D) :
    TracesBounds P D.aT D.trG D.trG2 D.Ncnt :=
  tracesBoundsG_of_factsG h

end PrimeSide

/-! ## §3.  [prop:PP]

Statement over `Mform` and `Defs.lean`'s `PX, PhiR, g`,
via the 𝒟 / 𝒪₁ / 𝒪₂ decomposition [eq:MPP]. -/

end Zeta23

end
