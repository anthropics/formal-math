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
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop T₀] with T hT'
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact (hT T hT').trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC.le)

/-- Weaken the majorant up to a constant: if `g ≤ c·g'` eventually then `EvBound f g → EvBound f g'`. -/
lemma mono_right' {f g g' : ℝ → ℝ} (h : EvBound f g) {c : ℝ} (hc : 0 < c)
    (hgg' : ∀ᶠ T in atTop, g T ≤ c * g' T) : EvBound f g' := by
  obtain ⟨C, hC, T₀, hT⟩ := h
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp hgg'
  refine ⟨C * c, mul_pos hC hc, max T₀ T₁, fun T hT' => (hT T (le_of_max_le_left hT')).trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hT₁ T (le_of_max_le_right hT')) hC.le

/-- An eventual pointwise bound with an explicit constant gives an `EvBound`. -/
lemma of_eventually_le {f g : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ T in atTop, |f T| ≤ c * g T) : EvBound f g := by
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp h
  exact ⟨c, hc, T₀, hT₀⟩

lemma eventually_le {f g : ℝ → ℝ} (h : EvBound f g) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T in atTop, |f T| ≤ C * g T := by
  obtain ⟨C, hC, T₀, hT⟩ := h
  exact ⟨C, hC, eventually_atTop.mpr ⟨T₀, hT⟩⟩

lemma add {f₁ f₂ g : ℝ → ℝ} (h₁ : EvBound f₁ g) (h₂ : EvBound f₂ g) :
    EvBound (fun T => f₁ T + f₂ T) g := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁.eventually_le
  obtain ⟨C₂, hC₂, h₂⟩ := h₂.eventually_le
  refine of_eventually_le (add_pos hC₁ hC₂) ?_
  filter_upwards [h₁, h₂] with T a b
  calc |f₁ T + f₂ T| ≤ |f₁ T| + |f₂ T| := abs_add_le _ _
    _ ≤ C₁ * g T + C₂ * g T := add_le_add a b
    _ = (C₁ + C₂) * g T := by ring

lemma sub {f₁ f₂ g : ℝ → ℝ} (h₁ : EvBound f₁ g) (h₂ : EvBound f₂ g) :
    EvBound (fun T => f₁ T - f₂ T) g := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁.eventually_le
  obtain ⟨C₂, hC₂, h₂⟩ := h₂.eventually_le
  refine of_eventually_le (add_pos hC₁ hC₂) ?_
  filter_upwards [h₁, h₂] with T a b
  calc |f₁ T - f₂ T| ≤ |f₁ T| + |f₂ T| := abs_sub _ _
    _ ≤ C₁ * g T + C₂ * g T := add_le_add a b
    _ = (C₁ + C₂) * g T := by ring

lemma const_mul {f g : ℝ → ℝ} (h : EvBound f g) (c : ℝ) :
    EvBound (fun T => c * f T) g := by
  obtain ⟨C, hC, h⟩ := h.eventually_le
  refine of_eventually_le (mul_pos (by positivity : (0:ℝ) < |c| + 1) hC) ?_
  filter_upwards [h, h.mono (fun T hT => (abs_nonneg _).trans hT)] with T a b
  rw [abs_mul, mul_assoc]
  calc |c| * |f T| ≤ |c| * (C * g T) := mul_le_mul_of_nonneg_left a (abs_nonneg c)
    _ ≤ (|c| + 1) * (C * g T) := by nlinarith

/-- Change `f` up to eventual pointwise domination. -/
lemma of_abs_le {f f' g : ℝ → ℝ} (h : EvBound f g) (h' : ∀ᶠ T in atTop, |f' T| ≤ |f T|) :
    EvBound f' g := by
  obtain ⟨C, hC, h⟩ := h.eventually_le
  refine of_eventually_le hC ?_
  filter_upwards [h, h'] with T a b using b.trans a

lemma congr_left {f f' g : ℝ → ℝ} (h : EvBound f g) (h' : ∀ᶠ T in atTop, f' T = f T) :
    EvBound f' g := h.of_abs_le (h'.mono fun T hT => by rw [hT])

lemma zero {g : ℝ → ℝ} (hg : ∀ᶠ T in atTop, 0 ≤ g T) : EvBound (fun _ => 0) g :=
  of_eventually_le one_pos (hg.mono fun _ h => by simpa using h)

end EvBound

/-! ## §1.  The scalar parameters of `Defs.lean` -/

namespace PaperParams

lemma l_tendsto_atTop : Tendsto l atTop atTop := by
  unfold l
  exact Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))

lemma ell1_eq (T : ℝ) : ell1 T = l T + (2 * Real.log 2 - 1) := by unfold ell1; ring

/-- `2 log 2 − 1 > 0`, so `ℓ₁ > l`. -/
lemma two_log_two_sub_one_pos : 0 < 2 * Real.log 2 - 1 := by
  have := Real.log_two_gt_d9
  linarith

lemma l_lt_ell1 (T : ℝ) : l T < ell1 T := by
  rw [ell1_eq]; linarith [two_log_two_sub_one_pos]

variable (P : Params)

lemma X_pos (T : ℝ) : 0 < P.X T := Real.exp_pos _

/-- `X = (T/2π)^λ` for `T > 0`. -/
lemma X_eq_rpow {T : ℝ} (hT : 0 < T) : P.X T = (T / (2 * π)) ^ P.lam := by
  unfold Params.X Params.L l
  rw [Real.rpow_def_of_pos (div_pos hT (by positivity)), mul_comm]

lemma L_tendsto_atTop (hP : 0 < P.lam) : Tendsto P.L atTop atTop := by
  unfold Params.L
  exact l_tendsto_atTop.const_mul_atTop hP

lemma log_l_tendsto_atTop : Tendsto (fun T => Real.log (l T)) atTop atTop :=
  Real.tendsto_log_atTop.comp l_tendsto_atTop

lemma eventually_l_ge (c : ℝ) : ∀ᶠ T in atTop, c ≤ l T := l_tendsto_atTop.eventually_ge_atTop c

lemma eventually_log_l_ge (c : ℝ) : ∀ᶠ T in atTop, c ≤ Real.log (l T) :=
  log_l_tendsto_atTop.eventually_ge_atTop c

lemma eventually_L_ge (hlam : 0 < P.lam) (c : ℝ) : ∀ᶠ T in atTop, c ≤ P.L T :=
  (L_tendsto_atTop P hlam).eventually_ge_atTop c

lemma l_le_ell1 (T : ℝ) : l T ≤ ell1 T := (l_lt_ell1 T).le

lemma eventually_ell1_le_two_l : ∀ᶠ T in atTop, ell1 T ≤ 2 * l T := by
  filter_upwards [eventually_l_ge 1] with T h
  rw [ell1_eq]
  have := Real.log_two_lt_d9
  linarith

/-- `L ≤ l` when `λ ≤ 1` and `l ≥ 0`. -/
lemma L_le_l (hlam1 : P.lam ≤ 1) {T : ℝ} (hl : 0 ≤ l T) : P.L T ≤ l T := by
  unfold Params.L; nlinarith

/-- `√X = (T/2π)^{λ/2}`. -/
lemma sqrt_X_eq {T : ℝ} (hT : 0 < T) : Real.sqrt (P.X T) = (T / (2 * π)) ^ (P.lam / 2) := by
  rw [X_eq_rpow P hT, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
  ring_nf

/-- `√X ≤ T^{λ/2}` for `T > 0` (as `T/2π ≤ T`). -/
lemma sqrt_X_le_rpow (hlam : 0 < P.lam) {T : ℝ} (hT : 0 < T) :
    Real.sqrt (P.X T) ≤ T ^ (P.lam / 2) := by
  rw [sqrt_X_eq P hT]
  apply Real.rpow_le_rpow (by positivity) _ (by linarith)
  rw [div_le_iff₀ (by positivity)]
  have := Real.pi_gt_three
  nlinarith

/-- `X ≤ T` eventually (`λ ≤ 1`). -/
lemma eventually_X_le_T (_hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) : ∀ᶠ T in atTop, P.X T ≤ T := by
  filter_upwards [eventually_ge_atTop (2 * π)] with T hT
  have hπ := Real.pi_gt_three
  have hT0 : 0 < T := by linarith
  rw [X_eq_rpow P hT0]
  have h1 : 1 ≤ T / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
  calc (T / (2 * π)) ^ P.lam ≤ (T / (2 * π)) ^ (1:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le h1 hlam1
    _ = T / (2 * π) := Real.rpow_one _
    _ ≤ T := by rw [div_le_iff₀ (by positivity)]; nlinarith

lemma eventually_one_le_X (hlam : 0 < P.lam) : ∀ᶠ T in atTop, 1 ≤ P.X T := by
  filter_upwards [eventually_L_ge P hlam 0] with T hL
  simpa [Params.X] using Real.one_le_exp hL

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
lemma calE_ge_w_div_L (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, P.w / P.L T ≤ P.calE T := by
  filter_upwards [calE_summands_nonneg hlam hw] with T ⟨_, h2, h3⟩
  unfold Params.calE; linarith

/-- `𝓔_T ≥ T^{λ/2-1}` for `T` large. -/
lemma calE_ge_rpow (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, T ^ (P.lam / 2 - 1) ≤ P.calE T := by
  filter_upwards [calE_summands_nonneg hlam hw] with T ⟨h1, h2, _⟩
  unfold Params.calE; linarith

/-- `𝓔_T ≥ (l²+X) log l /(T l)` for `T` large. -/
lemma calE_ge_mid (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T) ≤ P.calE T := by
  filter_upwards [calE_summands_nonneg hlam hw] with T ⟨h1, _, h3⟩
  unfold Params.calE; linarith

lemma calE_nonneg_eventually (hlam : 0 < P.lam) (hw : 0 ≤ P.w) :
    ∀ᶠ T in atTop, 0 ≤ P.calE T := by
  filter_upwards [calE_summands_nonneg hlam hw] with T ⟨h1, h2, h3⟩
  unfold Params.calE; linarith

/-- `𝓔_T → 0` as `T → ∞`, for every fixed `0 < λ ≤ 1` and `w` (the paper [thm:traces]:
  "`𝓔_T ≪_λ w/L + T^{λ−1} log l` (λ<1), `𝓔_T ≪ w/L + log l / l` (λ=1)"; and `L = λ l → ∞`). -/
theorem calE_tendsto_zero (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) (hw : 0 ≤ P.w) :
    Tendsto P.calE atTop (𝓝 0) := by
  -- w / L → 0
  have h1 : Tendsto (fun T => P.w / P.L T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (L_tendsto_atTop P hlam)
  -- T^{λ/2 - 1} → 0
  have h3 : Tendsto (fun T : ℝ => T ^ (P.lam / 2 - 1)) atTop (𝓝 0) := by
    have : P.lam / 2 - 1 = -(1 - P.lam / 2) := by ring
    rw [this]; exact tendsto_rpow_neg_atTop (by linarith)
  -- l² / T → 0
  have h2a : Tendsto (fun T => l T ^ 2 / T) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop (2 * π) 0 2 (by positivity)).comp
      (tendsto_id.atTop_div_const (show (0:ℝ) < 2 * π by positivity))
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp only [Function.comp, l, id, add_zero]
    rw [mul_div_cancel₀ _ (by positivity)]
  -- log l / l → 0
  have h2b : Tendsto (fun T => Real.log (l T) / l T) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp l_tendsto_atTop
    simpa [Function.comp_def] using this
  have hsum : Tendsto (fun T => P.w / P.L T + (l T ^ 2 / T + Real.log (l T) / l T)
      + T ^ (P.lam / 2 - 1)) atTop (𝓝 0) := by
    simpa using (h1.add (h2a.add h2b)).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (calE_nonneg_eventually hlam hw) ?_
  filter_upwards [eventually_l_ge 1, eventually_X_le_T P hlam hlam1, eventually_ge_atTop 1]
    with T hl hXT hT
  unfold Params.calE
  have hlog0 : 0 ≤ Real.log (l T) := Real.log_nonneg hl
  have hlogle : Real.log (l T) ≤ l T := Real.log_le_self (by linarith)
  have hX0 : 0 ≤ P.X T := (X_pos P T).le
  have hl0 : 0 < l T := by linarith only [hl]
  have hT0 : 0 < T := by linarith only [hT]
  have e1 : l T ^ 2 * Real.log (l T) / (T * l T) ≤ l T ^ 2 / T := by
    rw [div_le_div_iff₀ (by positivity) hT0]
    nlinarith only [hlogle, mul_nonneg (sq_nonneg (l T)) hT0.le]
  have e2 : P.X T * Real.log (l T) / (T * l T) ≤ Real.log (l T) / l T := by
    rw [div_le_div_iff₀ (by positivity) hl0]
    nlinarith only [hXT, mul_nonneg hlog0 hl0.le]
  have e3 : (l T ^ 2 + P.X T) * Real.log (l T) / (T * l T)
      = l T ^ 2 * Real.log (l T) / (T * l T) + P.X T * Real.log (l T) / (T * l T) := by ring
  linarith only [e1, e2, e3]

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

/-- From `N − Tℓ/(2π) = O(l)` and `l ≤ ℓ` eventually: `T l/(4π) ≤ N`. -/
lemma Ncnt_lower_of {Ncnt ℓ : ℝ → ℝ}
    (hrvm : EvBound (fun T => Ncnt T - T * ℓ T / (2 * π)) l)
    (hℓ : ∀ᶠ T in atTop, l T ≤ ℓ T) :
    ∀ᶠ T in atTop, T * l T / (4 * π) ≤ Ncnt T := by
  obtain ⟨A, hA, hN⟩ := hrvm.eventually_le
  filter_upwards [hN, eventually_ge_atTop (4 * π * A), eventually_l_ge 0, hℓ]
    with T hN hTA hl hle
  have hπ := Real.pi_pos
  have h1 : -(A * l T) ≤ Ncnt T - T * ℓ T / (2 * π) := (abs_le.mp hN).1
  have h2 : T * l T ≤ T * ℓ T := mul_le_mul_of_nonneg_left hle (by nlinarith)
  have h3 : T * l T / (2 * π) ≤ T * ℓ T / (2 * π) :=
    div_le_div_of_nonneg_right h2 (by positivity)
  have h4 : T * l T / (4 * π) = T * l T / (2 * π) - T * l T / (4 * π) := by ring
  have h5 : A * l T ≤ T * l T / (4 * π) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

/-- From `T l/(4π) ≤ N` eventually: `T ≤ 4π N`. -/
lemma T_le_Ncnt_of {Ncnt : ℝ → ℝ}
    (hN : ∀ᶠ T in atTop, T * l T / (4 * π) ≤ Ncnt T) :
    ∀ᶠ T in atTop, T ≤ 4 * π * Ncnt T := by
  filter_upwards [hN, eventually_l_ge 1, eventually_ge_atTop 0] with T hN hl hT
  have hπ := Real.pi_pos
  have : T * l T ≤ 4 * π * Ncnt T := by rw [div_le_iff₀ (by positivity)] at hN; linarith
  nlinarith

/-- From `T l/(4π) ≤ N` eventually: `0 < N`. -/
lemma Ncnt_pos_of {Ncnt : ℝ → ℝ}
    (hN : ∀ᶠ T in atTop, T * l T / (4 * π) ≤ Ncnt T) :
    ∀ᶠ T in atTop, 0 < Ncnt T := by
  filter_upwards [hN, eventually_l_ge 1, eventually_ge_atTop 1] with T hN hl hT
  have hπ := Real.pi_pos
  have h0 : (0:ℝ) < T * l T / (4 * π) := by positivity
  linarith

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
      errEnds := by
  have e3 := h.prop_mumu.mono_right' one_pos (dom.mono fun _ h => h.1)
  have e4 := h.prop_PP.mono_right' one_pos (dom.mono fun _ h => h.2.1)
  have e5 := h.cross_muP.mono_right' one_pos (dom.mono fun _ h => h.2.2.1)
  have e6 := h.cross_muPi.mono_right' one_pos (dom.mono fun _ h => h.2.2.2.1)
  have e7 := h.cross_PPi.mono_right' one_pos (dom.mono fun _ h => h.2.2.2.2.1)
  have e8 := h.cross_PiPi.mono_right' one_pos (dom.mono fun _ h => h.2.2.2.2.2)
  have S := h.lem_ends.add (e3.add (e4.add (((e5.const_mul 2).add (e6.const_mul 2)).add
    ((e7.const_mul 2).add e8))))
  refine S.congr_left ?_
  filter_upwards [h.Msplit] with T hM
  rw [hM]; ring

end assemblyBase

/-- Shared 6-way dominance helper for `tr2_first` (used in `PrimeSideB` and `XiPrime/PrimeSide/Traces`). -/
lemma tr2_dom_of {T lT L X errPP errMuP errPPi R : ℝ}
    (hT : 1 ≤ T) (hl : 1 ≤ lT) (hL : 1 ≤ L) (hX : 1 ≤ X) (hLl : L ≤ lT)
    (h1 : lT ^ 2 * Real.log lT ≤ R) (h2 : L * lT * X ≤ R)
    (hPP : errPP ≤ R) (hMuP : errMuP ≤ R) (hPPi : errPPi ≤ R) :
    lT ^ 2 * Real.log L ≤ 1 * R ∧ errPP ≤ 1 * R ∧ errMuP ≤ 1 * R ∧
      lT * L * Real.sqrt X ≤ 1 * R ∧ errPPi ≤ 1 * R ∧ L * X / T ≤ 1 * R := by
  have hlogL : Real.log L ≤ Real.log lT := Real.log_le_log (by linarith) hLl
  have hsX : Real.sqrt X ≤ X := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hLX : L * X ≤ L * lT * X := by calc L * X = L * 1 * X := by ring
    _ ≤ L * lT * X := by gcongr
  rw [one_mul]
  exact ⟨(mul_le_mul_of_nonneg_left hlogL (sq_nonneg _)).trans h1, hPP, hMuP,
    le_trans (show lT * L * Real.sqrt X ≤ L * lT * X by
      calc lT * L * Real.sqrt X ≤ lT * L * X := by gcongr
        _ = L * lT * X := by ring) h2,
    hPPi, ((div_le_self (by positivity) hT).trans hLX).trans h2⟩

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
    calc P.L T * l T * P.X T = P.L T * l T * 1 * (0 + P.X T) := by ring
      _ ≤ P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T) := by gcongr; nlinarith
  exact tr2_dom_of hT hl hL hX hLl
    (by calc l T ^ 2 * Real.log (l T) = 1 * l T * Real.log (l T) * l T := by ring
          _ ≤ P.L T * l T * Real.log (l T) * (l T ^ 2 + P.X T) := by gcongr; nlinarith)
    h2
    (le_trans (show P.L T ^ 2 * P.X T ≤ P.L T * l T * P.X T by
      calc P.L T ^ 2 * P.X T = P.L T * P.L T * P.X T := by ring
        _ ≤ P.L T * l T * P.X T := by gcongr) h2)
    (le_trans (show l T * Real.sqrt (P.X T) ≤ P.L T * l T * P.X T by
      calc l T * Real.sqrt (P.X T) = 1 * l T * Real.sqrt (P.X T) := by ring
        _ ≤ P.L T * l T * P.X T := by gcongr) h2)
    (le_trans (show P.L T * P.X T ≤ P.L T * l T * P.X T by
      calc P.L T * P.X T = P.L T * 1 * P.X T := by ring
        _ ≤ P.L T * l T * P.X T := by gcongr) h2)

section assembly
variable {ell1f : ℝ → ℝ} {D} (h : FactsG ell1f D)
include h

/-- [eq:tr1], first equality — this is [prop:trace] verbatim. -/
theorem tr1 : EvBound (fun T => D.trG T - D.aT T * P.L T * D.Ncnt T)
    (fun T => P.L T * Real.sqrt (P.X T)) := h.prop_trace

/-- [eq:tr1], second equality: `tr G̃ = L N(T,2T)(1 + O(𝓔_T))`. -/
theorem tr1' : EvBound (fun T => D.trG T - P.L T * D.Ncnt T)
    (fun T => P.calE T * (P.L T * D.Ncnt T)) := by
  obtain ⟨C₁, hC₁, h1⟩ := h.prop_trace.eventually_le
  have hlam := h.lam_pos
  have hw : 0 ≤ P.w := by linarith [h.one_le_w]
  refine EvBound.of_eventually_le (c := 4 * π * C₁ + 2) (by positivity) ?_
  filter_upwards [h1, h.abdef, calE_ge_w_div_L hlam hw, calE_ge_rpow hlam hw,
    calE_nonneg_eventually hlam hw, h.T_le_Ncnt, h.Ncnt_pos, eventually_ge_atTop 1,
    eventually_L_ge P hlam 1] with T h1 hab hEw hEr hE0 hTN hN0 hT1 hL1
  obtain ⟨hb1, hba, ha1⟩ := hab
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ P.L T := by linarith
  set N := D.Ncnt T
  set L := P.L T
  set E := P.calE T
  have hLN : 0 ≤ L * N := mul_nonneg hL0 hN0.le
  have hA : |D.aT T * L * N - L * N| ≤ 2 * E * (L * N) := by
    have : D.aT T * L * N - L * N = -((1 - D.aT T) * (L * N)) := by ring
    rw [this, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) hLN)]
    have h2 : 1 - D.aT T ≤ 2 * E := by
      have : 2 * P.w / L = 2 * (P.w / L) := by ring
      linarith
    exact mul_le_mul_of_nonneg_right h2 hLN
  have hB : C₁ * (L * Real.sqrt (P.X T)) ≤ 4 * π * C₁ * (E * (L * N)) := by
    have hs : Real.sqrt (P.X T) ≤ T ^ (P.lam / 2 - 1) * T := by
      rw [rpow_half_sub_one_mul hT0]; exact sqrt_X_le_rpow P hlam hT0
    have hs2 : T ^ (P.lam / 2 - 1) * T ≤ E * (4 * π * N) :=
      mul_le_mul hEr hTN hT0.le hE0
    calc C₁ * (L * Real.sqrt (P.X T)) ≤ C₁ * (L * (E * (4 * π * N))) := by
          gcongr; exact hs.trans hs2
      _ = 4 * π * C₁ * (E * (L * N)) := by ring
  calc |D.trG T - L * N|
      ≤ |D.trG T - D.aT T * L * N| + |D.aT T * L * N - L * N| := abs_sub_le _ _ _
    _ ≤ C₁ * (L * Real.sqrt (P.X T)) + 2 * E * (L * N) := add_le_add h1 hA
    _ ≤ 4 * π * C₁ * (E * (L * N)) + 2 * E * (L * N) := by linarith
    _ = (4 * π * C₁ + 2) * (E * (L * N)) := by ring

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
  have hπ : 0 < π := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := by linarith
  have hl0 : 0 < lT := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hlog0 : 0 ≤ Real.log lT := by linarith
  have hX0 : 0 ≤ X := by linarith
  have hM0 : 0 ≤ M₂ := le_trans (by positivity) hMa
  have hE_L : 1 / L ≤ E := le_trans (by gcongr) hEw
  have hE_l2 : 1 / lT ^ 2 ≤ E := by
    refine le_trans ?_ hE_L
    rw [div_le_div_iff₀ (by positivity) hL0, one_mul, one_mul]
    calc L ≤ lT := hLl
      _ = lT * 1 := (mul_one _).symm
      _ ≤ lT * lT := by gcongr
      _ = lT ^ 2 := (sq lT).symm
  -- Piece A: R ≤ 2πκ E M₂
  have hA : L * lT * Real.log lT * (lT ^ 2 + X) ≤ 2 * π * κ * (E * M₂) := by
    have h1 : (lT ^ 2 + X) * Real.log lT / (T * lT) * (T * L * ℓ ^ 2 / (2 * π * κ)) ≤ E * M₂ :=
      mul_le_mul hEmid hMa (by positivity) hE0
    have h2 : 2 * π * κ * ((lT ^ 2 + X) * Real.log lT / (T * lT) * (T * L * ℓ ^ 2 / (2 * π * κ)))
        = L * Real.log lT * (lT ^ 2 + X) * ℓ ^ 2 / lT := by
      field_simp
    have h3 : L * lT * Real.log lT * (lT ^ 2 + X) ≤ L * Real.log lT * (lT ^ 2 + X) * ℓ ^ 2 / lT := by
      rw [le_div_iff₀ hl0]
      have hll : lT * lT ≤ ℓ ^ 2 := by rw [sq]; exact mul_le_mul hℓl hℓl hl0.le hℓ0.le
      have h0 : 0 ≤ L * Real.log lT * (lT ^ 2 + X) := by positivity
      calc L * lT * Real.log lT * (lT ^ 2 + X) * lT = L * Real.log lT * (lT ^ 2 + X) * (lT * lT) := by
            ring
        _ ≤ L * Real.log lT * (lT ^ 2 + X) * ℓ ^ 2 := by gcongr
    calc L * lT * Real.log lT * (lT ^ 2 + X)
        ≤ L * Real.log lT * (lT ^ 2 + X) * ℓ ^ 2 / lT := h3
      _ = 2 * π * κ * ((lT ^ 2 + X) * Real.log lT / (T * lT) * (T * L * ℓ ^ 2 / (2 * π * κ))) :=
            h2.symm
      _ ≤ 2 * π * κ * (E * M₂) := by gcongr
  -- Piece B1: |2π b L (I2 − Tℓ²/(4π²))| ≤ κ Cμ E M₂
  have hB1 : |2 * π * b * L * (I2 - T * ℓ ^ 2 / (4 * π ^ 2))| ≤ κ * Cμ * (E * M₂) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * π * b * L)]
    calc 2 * π * b * L * |I2 - T * ℓ ^ 2 / (4 * π ^ 2)|
        ≤ 2 * π * 1 * L * (Cμ * (T * ℓ ^ 2 / (4 * π ^ 2) / lT ^ 2)) := by gcongr
      _ = κ * Cμ * ((1 / lT ^ 2) * (T * L * ℓ ^ 2 / (2 * π * κ))) := by field_simp; ring
      _ ≤ κ * Cμ * (E * M₂) := by gcongr
  -- Piece B3: |T/π (S − S0)| ≤ 2κ CS E M₂
  have hB3 : |T / π * (S - S0)| ≤ 2 * κ * CS * (E * M₂) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ T / π)]
    have hLℓ2 : L / ℓ ^ 2 ≤ 1 / L := by
      rw [div_le_div_iff₀ (by positivity) hL0]
      have hLℓ : L ≤ ℓ := le_trans hLl hℓl
      nlinarith
    calc T / π * |S - S0| ≤ T / π * (CS * L ^ 2) := by gcongr
      _ = 2 * κ * CS * ((L / ℓ ^ 2) * (T * L * ℓ ^ 2 / (2 * π * κ))) := by field_simp
      _ ≤ 2 * κ * CS * ((1 / L) * M₂) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul hLℓ2 hMa (by positivity) (by positivity)
      _ ≤ 2 * κ * CS * (E * M₂) := by gcongr
  have hsplit : (2 * π * b * L * I2 + T / π * S) - (b * (T * L * ℓ ^ 2 / (2 * π)) + T / π * S0)
      = 2 * π * b * L * (I2 - T * ℓ ^ 2 / (4 * π ^ 2)) + T / π * (S - S0) := by
    field_simp; ring
  calc |G2 - (b * (T * L * ℓ ^ 2 / (2 * π)) + T / π * S0)|
      ≤ |G2 - (2 * π * b * L * I2 + T / π * S)|
        + |(2 * π * b * L * I2 + T / π * S) - (b * (T * L * ℓ ^ 2 / (2 * π)) + T / π * S0)| :=
        abs_sub_le _ _ _
    _ ≤ CR * (L * lT * Real.log lT * (lT ^ 2 + X))
        + (|2 * π * b * L * (I2 - T * ℓ ^ 2 / (4 * π ^ 2))| + |T / π * (S - S0)|) := by
        gcongr; rw [hsplit]; exact abs_add_le _ _
    _ ≤ CR * (2 * π * κ * (E * M₂)) + (κ * Cμ * (E * M₂) + 2 * κ * CS * (E * M₂)) := by gcongr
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
  have hπ : 0 < π := Real.pi_pos
  have hT0 : 0 < T := by linarith
  have hL0 : 0 < L := by linarith
  have hw0 : 0 ≤ w := by linarith
  have hb0 : 0 ≤ b := by
    have : 2 * w / L ≤ 1 := by rw [div_le_one hL0]; linarith only [hL2w]
    linarith only [this, hb1]
  set M₂ := T * L / (2 * π) * (ℓ ^ 2 + L ^ 2 / 3) with hM₂def
  have hMa : T * L * ℓ ^ 2 / (2 * π * 1) ≤ M₂ := by
    rw [hM₂def, mul_one]
    have : T * L / (2 * π) * (ℓ ^ 2 + L ^ 2 / 3) = T * L * ℓ ^ 2 / (2 * π) + T * L ^ 3 / (6 * π) := by ring
    linarith only [this, show 0 ≤ T * L ^ 3 / (6 * π) by positivity]
  have hM0 : 0 ≤ M₂ := le_trans (by positivity) hMa
  have hSlo' : -((Cl + 2 * w) * L ^ 2) ≤ S - L ^ 3 / 6 := by
    have h2 : -(2 * w * L ^ 2) ≤ (L - 2 * w) ^ 3 / 6 - L ^ 3 / 6 := by
      have e : (L - 2 * w) ^ 3 / 6 - L ^ 3 / 6 - (-(2 * w * L ^ 2))
          = w * (L ^ 2 - (4 / 3) * w ^ 2 + 2 * w * L) := by ring
      have hsq : (2 * w) * (2 * w) ≤ L * L := mul_le_mul hL2w hL2w (by linarith only [hw0]) hL0.le
      have : 0 ≤ w * (L ^ 2 - (4 / 3) * w ^ 2 + 2 * w * L) :=
        mul_nonneg hw0 (by linarith only [hsq, mul_nonneg hw0 hL0.le, sq_nonneg w])
      linarith only [e, this]
    linarith only [h2, hSlo]
  have hS : |S - L ^ 3 / 6| ≤ (Cu + Cl + 2 * w) * L ^ 2 := by
    rw [abs_le]
    constructor <;> linarith only [hSlo', hSup, mul_nonneg hCu (sq_nonneg L),
      mul_nonneg hCl (sq_nonneg L), mul_nonneg hw0 (sq_nonneg L)]
  have hcore := tr2_pointwise_of T L ℓ lT X E S (L ^ 3 / 6) I2 b M₂ G2 w 1 CR Cμ (Cu + Cl + 2 * w)
    hT hL hl hlog hX hℓl hLl hw one_pos hb0 hble1 hMa hE0 hEw hEmid hCR hCμ (by positivity)
    hR hμ hS
  have hB2 : |(b - 1) * (T * L * ℓ ^ 2 / (2 * π))| ≤ 2 * (E * M₂) := by
    rw [abs_mul, abs_of_nonpos (by linarith only [hble1]), abs_of_nonneg (by positivity)]
    have hMa' : T * L * ℓ ^ 2 / (2 * π) ≤ M₂ := by simpa using hMa
    calc -(b - 1) * (T * L * ℓ ^ 2 / (2 * π)) ≤ (2 * w / L) * M₂ :=
          mul_le_mul (by linarith only [hb1]) hMa' (by positivity) (by positivity)
      _ = 2 * ((w / L) * M₂) := by ring
      _ ≤ 2 * (E * M₂) := by gcongr
  have hdiff : (b * (T * L * ℓ ^ 2 / (2 * π)) + T / π * (L ^ 3 / 6)) - M₂
      = (b - 1) * (T * L * ℓ ^ 2 / (2 * π)) := by rw [hM₂def]; ring
  calc |G2 - M₂|
      ≤ |G2 - (b * (T * L * ℓ ^ 2 / (2 * π)) + T / π * (L ^ 3 / 6))|
        + |(b * (T * L * ℓ ^ 2 / (2 * π)) + T / π * (L ^ 3 / 6)) - M₂| := abs_sub_le _ _ _
    _ ≤ (2 * π * 1 * CR + 1 * Cμ + 2 * 1 * (Cu + Cl + 2 * w)) * (E * M₂) + 2 * (E * M₂) := by
        rw [hdiff]; exact add_le_add hcore hB2
    _ ≤ (2 * π * CR + Cμ + 2 + 6 * (Cu + Cl + 2 * w)) * (E * M₂) := by
        have hEM0 : 0 ≤ E * M₂ := mul_nonneg hE0 hM0
        nlinarith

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
  obtain ⟨CR, hCR, hR⟩ := hR.eventually_le
  obtain ⟨Cμ, hCμ, hμ⟩ := hμ.eventually_le
  obtain ⟨Cu, hCu, hu⟩ := hSup.eventually_le
  obtain ⟨Cl, hCl, hlo⟩ := hSlo.eventually_le
  refine EvBound.of_eventually_le
    (c := 2 * π * CR + Cμ + 2 + 6 * (Cu + Cl + 2 * P.w)) (by positivity) ?_
  filter_upwards [hR, hμ, hu, hlo, hab, hℓ, regime_of P hlam hlam1, calE_ge_w_div_L hlam hw,
    calE_ge_mid hlam hw, calE_nonneg_eventually hlam hw, eventually_L_ge P hlam (2 * P.w)]
    with T hR hμ hu hlo hab hle hreg hEw hEmid hE0 hL2w
  obtain ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩ := hreg
  obtain ⟨hb1, hble1⟩ := hab
  have hSup' : sumL2g T - P.L T ^ 3 / 6 ≤ Cu * P.L T ^ 2 := by
    rw [abs_of_nonneg (le_max_right _ _)] at hu
    exact (le_max_left _ _).trans hu
  have hSlo' : -(Cl * P.L T ^ 2) ≤ sumL2g T - (P.L T - 2 * P.w) ^ 3 / 6 :=
    (abs_le.mp hlo).1.trans (min_le_left _ _)
  exact tr2_pointwise T (P.L T) (ℓ T) (l T) (P.X T) (P.calE T) (sumL2g T) (intMu2 T)
    (bT T) (trG2 T) P.w CR Cμ Cu Cl hT hL hl hlog hX hle hLl hw1 hL2w hb1 hble1
    hE0 hEw hEmid hCR.le hCμ.le hCu.le hCl.le hR hμ hSup' hSlo'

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
  have hπ : 0 < π := Real.pi_pos
  have hT0 : 0 < T := by linarith only [hT]
  have hℓ0 : 0 < ℓ := by linarith only [hℓ1]
  set Φ₀ := cR * N with hΦ₀def
  have hΦ0 : 0 < Φ₀ := mul_pos hcR0 hN0
  have key : Φ₀ * M₂ = (aa * L) ^ 2 * N * (T * ℓ / (2 * π)) := by
    rw [hΦ₀def]; linear_combination N * hkey
  set α := G - aa * L * N with hαdef
  set bb := G2 - M₂ with hbbdef
  set δ := N - T * ℓ / (2 * π) with hδdef
  have hbb : |bb| ≤ C₂ * (E * M₂) := h2
  have hG2low : M₂ / 2 ≤ G2 := by
    have hx1 : -(C₂ * (E * M₂)) ≤ bb := (abs_le.mp hbb).1
    have hx2 : C₂ * (E * M₂) ≤ 1 / 2 * M₂ := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs2 hM0.le
    linarith only [hx1, hx2, hbbdef]
  have hG2pos : 0 < G2 := lt_of_lt_of_le (by positivity) hG2low
  have hid : G ^ 2 - Φ₀ * G2 = (aa * L) ^ 2 * N * δ + 2 * (aa * L * N) * α + α ^ 2 - Φ₀ * bb := by
    have hG : G = aa * L * N + α := by rw [hαdef]; ring
    have hG2 : G2 = M₂ + bb := by rw [hbbdef]; ring
    rw [hG, hG2, hδdef]
    linear_combination (-1 : ℝ) * key
  have hLN0 : 0 ≤ aa * L * N := by positivity
  have hNup : N ≤ T * ℓ / (2 * π) + A * ℓ := by
    have := (abs_le.mp hN).2
    nlinarith only [this, hℓl, hA]
  have hLN2 : (aa * L * N) ^ 2 ≤ 2 * (Φ₀ * M₂) := by
    rw [key]
    have h' : (aa * L * N) ^ 2 = (aa * L) ^ 2 * N * N := by ring
    rw [h']
    have hc : (aa * L) ^ 2 * N * N ≤ (aa * L) ^ 2 * N * (T * ℓ / (2 * π) + A * ℓ) :=
      mul_le_mul_of_nonneg_left hNup (by positivity)
    have hd : (aa * L) ^ 2 * N * (A * ℓ) ≤ (aa * L) ^ 2 * N * (T * ℓ / (2 * π)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ (by positivity)]
      nlinarith only [hTA, hℓ0, hA]
    nlinarith only [hc, hd]
  have t1 : |(aa * L) ^ 2 * N * δ| ≤ 2 * π * A * (E * (Φ₀ * M₂)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (aa * L) ^ 2 * N)]
    calc (aa * L) ^ 2 * N * |δ| ≤ (aa * L) ^ 2 * N * (A * ℓ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact hN.trans (mul_le_mul_of_nonneg_left hℓl hA)
      _ = 2 * π * A * ((1 / T) * (Φ₀ * M₂)) := by rw [key]; field_simp
      _ ≤ 2 * π * A * (E * (Φ₀ * M₂)) := by gcongr
  have t2 : |2 * (aa * L * N) * α| ≤ 4 * C₁ * (E * (Φ₀ * M₂)) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (aa * L * N))]
    calc 2 * (aa * L * N) * |α| ≤ 2 * (aa * L * N) * (C₁ * (E * (aa * L * N))) := by gcongr
      _ = 2 * C₁ * E * (aa * L * N) ^ 2 := by ring
      _ ≤ 2 * C₁ * E * (2 * (Φ₀ * M₂)) := by gcongr
      _ = 4 * C₁ * (E * (Φ₀ * M₂)) := by ring
  have t3 : |α ^ 2| ≤ C₁ * (E * (Φ₀ * M₂)) := by
    rw [abs_pow]
    calc |α| ^ 2 ≤ (C₁ * (E * (aa * L * N))) ^ 2 := by gcongr
      _ = (C₁ * E) * (C₁ * E) * (aa * L * N) ^ 2 := by ring
      _ ≤ (C₁ * E) * (1 / 2) * (2 * (Φ₀ * M₂)) := by gcongr
      _ = C₁ * (E * (Φ₀ * M₂)) := by ring
  have t4 : |Φ₀ * bb| ≤ C₂ * (E * (Φ₀ * M₂)) := by
    rw [abs_mul, abs_of_pos hΦ0]
    calc Φ₀ * |bb| ≤ Φ₀ * (C₂ * (E * M₂)) := by gcongr
      _ = C₂ * (E * (Φ₀ * M₂)) := by ring
  have hnum : |G ^ 2 - Φ₀ * G2| ≤ (2 * π * A + 5 * C₁ + C₂) * (E * (Φ₀ * M₂)) := by
    rw [hid]
    calc |(aa * L) ^ 2 * N * δ + 2 * (aa * L * N) * α + α ^ 2 - Φ₀ * bb|
        ≤ |(aa * L) ^ 2 * N * δ| + |2 * (aa * L * N) * α| + |α ^ 2| + |Φ₀ * bb| := by
          refine (abs_sub _ _).trans ?_
          linarith only [abs_add_three ((aa * L) ^ 2 * N * δ) (2 * (aa * L * N) * α) (α ^ 2)]
      _ ≤ 2 * π * A * (E * (Φ₀ * M₂)) + 4 * C₁ * (E * (Φ₀ * M₂)) + C₁ * (E * (Φ₀ * M₂))
          + C₂ * (E * (Φ₀ * M₂)) := by gcongr
      _ = (2 * π * A + 5 * C₁ + C₂) * (E * (Φ₀ * M₂)) := by ring
  have hq : G ^ 2 / G2 - Φ₀ = (G ^ 2 - Φ₀ * G2) / G2 := by field_simp
  rw [hq, abs_div, abs_of_pos hG2pos, div_le_iff₀ hG2pos]
  calc |G ^ 2 - Φ₀ * G2| ≤ (2 * π * A + 5 * C₁ + C₂) * (E * (Φ₀ * M₂)) := hnum
    _ = 2 * (2 * π * A + 5 * C₁ + C₂) * (E * Φ₀) * (M₂ / 2) := by ring
    _ ≤ 2 * (2 * π * A + 5 * C₁ + C₂) * (E * Φ₀) * G2 := by gcongr

omit h in
/-- The pointwise inequality behind [eq:ratio], every quantity a real variable.  Here
`Φ₀ := F(L/ℓ)·N` and the identity `F(λ₁) N · (TL/2π)(ℓ² + L²/3) = L² N · Tℓ/2π` is where the
paper's `F(λ₁)`, `λ₁ = L/ℓ₁`, is checked. -/
lemma ratio_pointwise (T L ℓ lT E N G G2 A C₁ C₂ : ℝ)
    (hT : 1 ≤ T) (hL : 0 < L) (hℓ1 : 1 ≤ ℓ) (hℓl : lT ≤ ℓ) (hN0 : 0 < N) (hE0 : 0 ≤ E)
    (hET : 1 / T ≤ E) (hA : 0 ≤ A) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hs1 : C₁ * E ≤ 1 / 2) (hs2 : C₂ * E ≤ 1 / 2) (hTA : 2 * π * A ≤ T)
    (h1 : |G - L * N| ≤ C₁ * (E * (L * N)))
    (h2 : |G2 - T * L / (2 * π) * (ℓ ^ 2 + L ^ 2 / 3)| ≤ C₂ * (E * (T * L / (2 * π) * (ℓ ^ 2 + L ^ 2 / 3))))
    (hN : |N - T * ℓ / (2 * π)| ≤ A * lT) :
    |G ^ 2 / G2 - Ffun (L / ℓ) * N| ≤ 2 * (2 * π * A + 5 * C₁ + C₂) * (E * (Ffun (L / ℓ) * N)) := by
  have hπ : 0 < π := Real.pi_pos
  have hT0 : 0 < T := by linarith only [hT]
  have hℓ0 : 0 < ℓ := by linarith only [hℓ1]
  have hM0 : 0 < T * L / (2 * π) * (ℓ ^ 2 + L ^ 2 / 3) := by positivity
  have hF0 : 0 < Ffun (L / ℓ) := by unfold Ffun; positivity
  have hkey : Ffun (L / ℓ) * (T * L / (2 * π) * (ℓ ^ 2 + L ^ 2 / 3))
      = (1 * L) ^ 2 * (T * ℓ / (2 * π)) := by unfold Ffun; field_simp
  exact ratio_pointwise_of T L ℓ lT E N G G2 (T * L / (2 * π) * (ℓ ^ 2 + L ^ 2 / 3)) 1
    (Ffun (L / ℓ)) A C₁ C₂ hT hL hℓ1 hℓl hN0 hE0 hET hA hC₁ hC₂ one_pos hM0 hF0 hs1 hs2 hTA
    hkey (by simpa using h1) h2 hN

omit h in
/-- Generic `[eq:ratio]` assembly over an arbitrary density-log `ℓ ≥ l`, window coefficient `aT`,
main term `M₂`, and ratio constant `cR` satisfying `cR * M₂ = (aT * L)² * (Tℓ/(2π))`. -/
theorem ratio_of (P : Params) {ℓ aT trG trG2 Ncnt M₂ cR : ℝ → ℝ}
    (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) (hw : 0 ≤ P.w)
    (hℓ : ∀ᶠ T in atTop, l T ≤ ℓ T)
    (hN0 : ∀ᶠ T in atTop, 0 < Ncnt T)
    (ha0 : ∀ᶠ T in atTop, 0 < aT T)
    (hM0 : ∀ᶠ T in atTop, 0 < M₂ T)
    (hcR0 : ∀ᶠ T in atTop, 0 < cR T)
    (hkey : ∀ᶠ T in atTop, cR T * M₂ T = (aT T * P.L T) ^ 2 * (T * ℓ T / (2 * π)))
    (h1 : EvBound (fun T => trG T - aT T * P.L T * Ncnt T)
        (fun T => P.calE T * (aT T * P.L T * Ncnt T)))
    (h2 : EvBound (fun T => trG2 T - M₂ T) (fun T => P.calE T * M₂ T))
    (hrvm : EvBound (fun T => Ncnt T - T * ℓ T / (2 * π)) l) :
    EvBound (fun T => trG T ^ 2 / trG2 T - cR T * Ncnt T)
      (fun T => P.calE T * (cR T * Ncnt T)) := by
  obtain ⟨C₁, hC₁, h1⟩ := h1.eventually_le
  obtain ⟨C₂, hC₂, h2⟩ := h2.eventually_le
  obtain ⟨A, hA, hN⟩ := hrvm.eventually_le
  have hcal := calE_tendsto_zero hlam hlam1 hw
  have hs1 : ∀ᶠ T in atTop, C₁ * P.calE T ≤ 1 / 2 := by
    filter_upwards [hcal.eventually (Iio_mem_nhds (show (0:ℝ) < 1 / (2 * C₁) by positivity))]
      with T hT
    rw [lt_div_iff₀ (by positivity)] at hT; linarith
  have hs2 : ∀ᶠ T in atTop, C₂ * P.calE T ≤ 1 / 2 := by
    filter_upwards [hcal.eventually (Iio_mem_nhds (show (0:ℝ) < 1 / (2 * C₂) by positivity))]
      with T hT
    rw [lt_div_iff₀ (by positivity)] at hT; linarith
  refine EvBound.of_eventually_le (c := 2 * (2 * π * A + 5 * C₁ + C₂)) (by positivity) ?_
  filter_upwards [h1, h2, hN, hs1, hs2, regime_of P hlam hlam1, hℓ, ha0, hM0, hcR0, hkey,
    calE_ge_rpow hlam hw, calE_nonneg_eventually hlam hw, hN0, eventually_ge_atTop (2 * π * A)]
    with T h1 h2 hN hs1 hs2 hreg hle ha0 hM0 hcR0 hkey hEr hE0 hN0 hTA
  obtain ⟨hT, hl, hlog, hL, hX, hLl, hXT⟩ := hreg
  have hET : 1 / T ≤ P.calE T := by
    refine le_trans ?_ hEr
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hT (by linarith)
  exact ratio_pointwise_of T (P.L T) (ℓ T) (l T) (P.calE T) (Ncnt T) (trG T) (trG2 T)
    (M₂ T) (aT T) (cR T) A C₁ C₂ hT (by linarith) (hl.trans hle) hle hN0 hE0 hET hA.le hC₁.le
    hC₂.le ha0 hM0 hcR0 hs1 hs2 hTA hkey h1 h2 hN

omit h in
/-- Specialisation of `ratio_of` to `aT = 1`, `cR = Ffun (L / ℓ)`, `M₂ = (TL/2π)(ℓ² + L²/3)`. -/
theorem ratio_Ffun_of (P : Params) {ℓ trG trG2 Ncnt : ℝ → ℝ}
    (hlam : 0 < P.lam) (hlam1 : P.lam ≤ 1) (hw : 0 ≤ P.w)
    (hℓ : ∀ᶠ T in atTop, l T ≤ ℓ T)
    (hN0 : ∀ᶠ T in atTop, 0 < Ncnt T)
    (h1 : EvBound (fun T => trG T - P.L T * Ncnt T) (fun T => P.calE T * (P.L T * Ncnt T)))
    (h2 : EvBound (fun T => trG2 T - T * P.L T / (2 * π) * (ℓ T ^ 2 + P.L T ^ 2 / 3))
        (fun T => P.calE T * (T * P.L T / (2 * π) * (ℓ T ^ 2 + P.L T ^ 2 / 3))))
    (hrvm : EvBound (fun T => Ncnt T - T * ℓ T / (2 * π)) l) :
    EvBound (fun T => trG T ^ 2 / trG2 T - Ffun (P.L T / ℓ T) * Ncnt T)
      (fun T => P.calE T * (Ffun (P.L T / ℓ T) * Ncnt T)) := by
  have hreg := regime_of P hlam hlam1
  refine ratio_of P (aT := fun _ => 1) hlam hlam1 hw hℓ hN0 (Eventually.of_forall fun _ => one_pos)
    ?_ ?_ ?_ (by simpa using h1) h2 hrvm
  · filter_upwards [hreg, hℓ] with T ⟨hT, hl, _, hL, _, _, _⟩ hle
    have : 0 < π := Real.pi_pos; have : 0 < ℓ T := by linarith
    positivity
  · filter_upwards [hreg, hℓ] with T ⟨_, hl, _, hL, _, _, _⟩ hle
    have : 0 < ℓ T := by linarith
    unfold Ffun; positivity
  · filter_upwards [hreg, hℓ] with T ⟨hT, hl, _, hL, _, _, _⟩ hle
    have : 0 < π := Real.pi_pos; have : 0 < ℓ T := by linarith
    unfold Ffun; field_simp

/-- [eq:ratio] over an arbitrary density log `ell1f ≥ l`. -/
theorem ratio : EvBound (fun T => D.trG T ^ 2 / D.trG2 T - Ffun (P.L T / ell1f T) * D.Ncnt T)
    (fun T => P.calE T * (Ffun (P.L T / ell1f T) * D.Ncnt T)) :=
  ratio_Ffun_of P h.lam_pos h.lam_le_one (by linarith [h.one_le_w])
    h.ell1_ge h.Ncnt_pos (tr1' h) (tr2 h) h.rvm

/-- **Theorem [thm:traces]** assembled over an arbitrary density log `ell1f ≥ l`
(shared by `ζ` and `L(s, χ)`). -/
theorem tracesBoundsG_of_factsG :
    TracesBoundsG P P.calE D.aT D.trG D.trG2
      (fun T => T * P.L T / (2 * π) * (ell1f T ^ 2 + P.L T ^ 2 / 3)) ell1f D.Ncnt where
  tr1 := tr1 h
  tr1' := tr1' h
  tr2 := tr2 h
  ratio := ratio h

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
