/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization.

Zeta23/XiPrime/PrimeSide/Traces.lean — ξ′ component, generalised-coefficient prime side: the output package
TracesBoundsXi and the ABSTRACT assembly FactsXi → TracesBoundsXi.

Mirror of Zeta23/ThmD/Traces.lean (DataD/FactsD → TracesBoundsD, the window-general [thm:traces])
with three changes, all forced by what XiPrime/Coeff.lean can deliver:
 * the §5 remainders carry the CRUDE coefficient majorants (Lemma 7.1(iii), Remark 7.2):
   prop_trace O(L√X·l), lem_ends O(L·l³·log l·(1+X)), prop_PP O(L·l²·X), cross_muP O(L·l²·√X),
   cross_PPi O(L·X·l) — each larger than the ζ shape by a power of l, each still o(main) at fixed
   λ < 1 because it sits behind X/T or √X/T;
 * the partial-summation field sumJ is in ε-form (the diagonal law Lemma 7.1(i) is
   "+ o(l²)"): Σ_N |c_N|²/N·g(log N) = (L³/2)·J_T + o(l²·L);
 * consequently the conclusions are Asymptotics.IsEquivalent statements (rate-free), proved with
   Mathlib's ~[atTop] algebra (mul/div/pow) instead of explicit-constant pointwise lemmas.
Everything here is about abstract real functions of T; no integrals, no coefficients.
-/
import Zeta23.ThmD.AssemblyD
import Zeta23.PrimeSideB
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

noncomputable section

open Real Filter Topology Asymptotics

namespace Zeta23
namespace XiPrime

open PaperParams PrimeSide

/-! ## The moment functional and the output package -/

/-- The window × density moment `J_T := (2/L³) · l · ∫_0^L D(y/l) g(y) dy`
(for `D(s) = s` this is ThmD's `J_T = (2/L³) ∫_0^L g(y) y dy` of [eq:abJ]; its T-limit for the window with
profile `v` is `jWin D λ v / λ`, XiPrime/Window.lean). -/
def JD (D g : ℝ → ℝ) (L l : ℝ) : ℝ := 2 / L ^ 3 * l * ∫ y in (0:ℝ)..L, (D (y / l) * g y)

/-- the second-trace main term `(TL/2π)(b ℓ₁² + L² J)` ([eq:ratio-general]; [XF′] Thm 8.1's `‖G̃‖²_F`). -/
def mainTr2Xi (P : Params) (bT JT : ℝ → ℝ) (T : ℝ) : ℝ :=
  T * P.L T / (2 * π) * (bT T * ell1 T ^ 2 + P.L T ^ 2 * JT T)

/-- **The ξ′ trace package** (mirror of `Zeta23.ThmD.TracesBoundsD` in rate-free form).  `aT, bT` are the
taper moments `L⁻¹∫φ², L⁻¹∫φ⁴`, `JT` the moment `JD D g_T (P.L T) (l T)`, `trG, trG2` the two prime-side
traces of `M̃ᵀ = Mᵀ/L`, and `Ncnt` any count with `Ncnt = T ℓ₁/2π + O(l)` (ξ′: N_{ξ′}(T,2T)). -/
structure TracesBoundsXi (P : Params) (aT bT JT trG trG2 Ncnt : ℝ → ℝ) : Prop where
  /-- [eq:tr1]': `tr G̃ ~ a L N` — [XF′] Thm 8.1 `tr Ĝ = N(1 + o(1))`. -/
  tr1' : trG ~[atTop] (fun T => aT T * P.L T * Ncnt T)
  /-- [eq:tr2]: `tr G̃² ~ (TL/2π)(b ℓ₁² + L² J_T)` — [XF′] Thm 8.1's `‖Ĝ‖²_F = (N/c)(1 + o(1))` before
  normalisation. -/
  tr2 : trG2 ~[atTop] mainTr2Xi P bT JT
  /-- hat-units second moment: `tr G̃²/(aL)² ~ cRatio(λ₁; a, b, J_T)⁻¹ · N` (`= ‖M̂ᵀ‖²_F`). -/
  frhat : (fun T => trG2 T / (aT T * P.L T) ^ 2)
    ~[atTop] (fun T => (ThmD.cRatio (P.lam1 T) (aT T) (bT T) (JT T))⁻¹ * Ncnt T)

/-! ## Little-o glue -/

/-- domination by a vanishing multiple gives little-o: |g| ≤ E·h eventually with E → 0. -/
lemma isLittleO_of_le_mul {g h E : ℝ → ℝ} (hE : Tendsto E atTop (𝓝 0))
    (hle : ∀ᶠ T in atTop, |g T| ≤ E T * h T) : g =o[atTop] h :=
  (IsBigO.of_bound 1 (hle.mono fun _ hT => by
    simpa [Real.norm_eq_abs] using hT.trans (le_abs_self _))).trans_isLittleO
    ((((isLittleO_one_iff ℝ).2 hE).mul_isBigO (isBigO_refl h atTop)).congr_right fun _ => by simp)

/-- an EvBound whose majorant is dominated by a vanishing multiple of h is little-o of h. -/
lemma evBound_isLittleO_of_le_mul {f g h E : ℝ → ℝ} (hf : EvBound f g)
    (hE : Tendsto E atTop (𝓝 0)) (hle : ∀ᶠ T in atTop, g T ≤ E T * h T) : f =o[atTop] h := by
  obtain ⟨C, hC, hfC⟩ := hf.eventually_le
  refine isLittleO_of_le_mul (E := fun T => C * E T) (by simpa using hE.const_mul C) ?_
  filter_upwards [hfC, hle] with T h1 h2
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hC.le)).trans_eq (mul_assoc _ _ _).symm

/-- two-sided δ-form of an asymptotic equivalence with an eventually nonnegative right side. -/
lemma eventually_abs_sub_le_of_isEquivalent {u v : ℝ → ℝ} (h : u ~[atTop] v)
    (hv : ∀ᶠ T in atTop, 0 ≤ v T) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, |u T - v T| ≤ δ * v T := by
  have := h.isLittleO.def hδ
  filter_upwards [this, hv] with T h1 h2
  simpa [Real.norm_eq_abs, abs_of_nonneg h2] using h1

/-! ## The scalar rates -/

section Rates
variable (P : Params)

/-- `l² X / T → 0` for `0 < λ < 1` (the one place `λ < 1` strictly is used: `X = (T/2π)^λ`). -/
lemma tendsto_l_sq_mul_X_div (hlam0 : 0 < P.lam) (hlam1 : P.lam < 1) :
    Tendsto (fun T => l T ^ 2 * P.X T / T) atTop (𝓝 0) := by
  have hs : 0 < (1 - P.lam) / 2 := by linarith
  have hlog : ∀ᶠ T : ℝ in atTop, Real.log T ^ 2 ≤ T ^ ((1 - P.lam) / 2) := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop 2 hs).bound one_pos, eventually_ge_atTop (1:ℝ)] with T hT hT1
    simpa [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log T)),
      abs_of_nonneg (Real.rpow_nonneg (by linarith : (0:ℝ) ≤ T) _)] using hT
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_rpow_neg_atTop hs)
    ((eventually_gt_atTop (0:ℝ)).mono fun T hT => by have := (X_pos P T).le; positivity) ?_
  filter_upwards [hlog, eventually_ge_atTop (2 * π), eventually_l_ge 0] with T hlogT hT hl0
  have hT0 : 0 < T := by linarith [Real.pi_gt_three]
  have hl : l T ≤ Real.log T := by
    rw [Assembly.log_eq_l_add hT0]; linarith [Real.log_nonneg (show (1:ℝ) ≤ 2 * π by linarith [Real.pi_gt_three])]
  have hX : P.X T ≤ T ^ P.lam := by
    rw [X_eq_rpow P hT0]; exact Real.rpow_le_rpow (by positivity) (div_le_self hT0.le (by linarith [Real.pi_gt_three])) hlam0.le
  have hX0 := (X_pos P T).le
  exact ((by gcongr : l T ^ 2 * P.X T / T ≤ Real.log T ^ 2 * T ^ P.lam / T).trans
    (by gcongr : _ ≤ T ^ ((1 - P.lam) / 2) * T ^ P.lam / T)).trans_eq
    (by rw [← Real.rpow_add hT0, div_eq_iff hT0.ne', ← Real.rpow_add_one hT0.ne']; congr 1; ring)

/-- `T^{λ/2 − 1} → 0` (λ < 2). -/
lemma tendsto_rpow_half_lam_sub_one (hlam : P.lam < 2) :
    Tendsto (fun T : ℝ => T ^ (P.lam / 2 - 1)) atTop (𝓝 0) := by
  simpa [neg_sub] using tendsto_rpow_neg_atTop (show (0:ℝ) < 1 - P.lam / 2 by linarith)

/-- `1/l² → 0`. -/
lemma tendsto_inv_l_sq : Tendsto (fun T => (l T ^ 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop two_ne_zero |>.comp l_tendsto_atTop)

/-- `1/T → 0` along atTop (named for uniformity). -/
lemma tendsto_inv_T : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero

end Rates

/-! ## Data and hypotheses of the abstract assembly -/

/-- the abstract real functions of T entering the ξ′ two-trace computation (extends
`PrimeSide.Data` with `JT`, where `sumL2g` holds the diagonal `Σ_{N≤X} |c_N|²/N · g(log N)`). -/
structure DataXi (P : Params) extends PrimeSide.Data P where
  /-- `J_T := (2/L³)·l·∫_0^L D(y/l) g(y) dy` -/
  JT : ℝ → ℝ

variable {P : Params} (D : DataXi P)

/-- the lem_ends-scale remainder `R_T := L·l³·log l·(1 + X)` that absorbs every first-form error. -/
def Rxi (P : Params) (T : ℝ) : ℝ := P.L T * l T ^ 3 * Real.log (l T) * (1 + P.X T)

/-- the comparison scale of the second trace: `M⋆ := T·L·l²` (`≤ 4π · mainTr2Xi`). -/
def Mstar (P : Params) (T : ℝ) : ℝ := T * P.L T * l T ^ 2

/-- **Hypotheses of the ξ′ two-trace assembly** = the §5 sub-results for the density
`ν = μ + cΠ·Π_X + P_c` with the crude coefficient majorants, + H-Γ's [eq:muints], + H-RvM-type count,
+ the window ranges.  Extends `PrimeSide.TraceFactsSpec`. -/
structure FactsXi : Prop extends toTraceFactsSpec : PrimeSide.TraceFactsSpec ell1
    (fun T => P.L T * Real.sqrt (P.X T) * l T) (Rxi P)
    (fun T => P.L T * l T ^ 2 * P.X T)
    (fun T => P.L T * l T ^ 2 * Real.sqrt (P.X T))
    (fun T => P.L T * P.X T * l T) D.toData where
  lam_lt_one : P.lam < 1
  /-- window ranges [eq:abJ]: `1/2 ≤ b ≤ a ≤ 1`, `0 ≤ J_T` eventually. -/
  ab_range : ∀ᶠ T in atTop, 1 / 2 ≤ D.bT T ∧ D.bT T ≤ D.aT T ∧ D.aT T ≤ 1 ∧ 0 ≤ D.JT T
  /-- partial summation from the ε-form diagonal law: `Σ |c_N|²/N g(log N) = (L³/2) J_T + o(l² L)`. -/
  sumJ : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop,
      |D.sumL2g T - P.L T ^ 3 / 2 * D.JT T| ≤ ε * (l T ^ 2 * P.L T)

/-! ## Exact identity -/

/-- the exact identity behind the hat-units second moment:
`M₂/(aL)² = cRatio(L/ℓ; a,b,J)⁻¹ · (Tℓ/2π)`. -/
private lemma frhat_identity (T L ℓ a b J : ℝ) (hL : L ≠ 0) (hℓ : ℓ ≠ 0) (ha : a ≠ 0) :
    T * L / (2 * π) * (b * ℓ ^ 2 + L ^ 2 * J) / (a * L) ^ 2
      = (ThmD.cRatio (L / ℓ) a b J)⁻¹ * (T * ℓ / (2 * π)) := by
  have hπ : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
  unfold ThmD.cRatio
  rw [inv_div]
  field_simp

/-! ## The assembly -/

section Assembly
variable {D} (h : FactsXi D)
include h

private lemma regime : ∀ᶠ T in atTop, 1 ≤ T ∧ 1 ≤ l T ∧ 1 ≤ Real.log (l T)
    ∧ 1 ≤ P.L T ∧ 1 ≤ P.X T ∧ P.L T ≤ l T ∧ P.X T ≤ T ∧ ell1 T ≤ 2 * l T := by
  filter_upwards [h.toTraceFactsSpec.regime, eventually_ell1_le_two_l] with T ⟨h1, h2, h3, h4, h5, hLl, h6⟩ h7
  exact ⟨h1, h2, h3, h4, h5, hLl, h6, h7⟩

private lemma Ncnt_lower : ∀ᶠ T in atTop, T * l T / (4 * π) ≤ D.Ncnt T := h.toTraceFactsSpec.Ncnt_lower

/-- `N ~ T ℓ₁ / 2π`. -/
lemma isEquivalent_Ncnt : D.Ncnt ~[atTop] (fun T => T * ell1 T / (2 * π)) :=
  evBound_isLittleO_of_le_mul (g := l) (E := fun T => 2 * π * T⁻¹) h.rvm
    (by simpa using tendsto_inv_T.const_mul (2 * π))
    ((eventually_gt_atTop (0:ℝ)).mono fun T hT => by
      have hπ := Real.pi_pos
      rw [show 2 * π * T⁻¹ * (T * ell1 T / (2 * π)) = ell1 T by field_simp]; exact l_le_ell1 T)

/-- **[eq:tr1]'**: `tr G̃ ~ a L N`. -/
theorem tr1' : D.trG ~[atTop] (fun T => D.aT T * P.L T * D.Ncnt T) := by
  show (D.trG - fun T => D.aT T * P.L T * D.Ncnt T) =o[atTop] _
  refine evBound_isLittleO_of_le_mul (E := fun T => 8 * π * T ^ (P.lam / 2 - 1)) h.prop_trace
    (by simpa using (tendsto_rpow_half_lam_sub_one P (by linarith [h.lam_lt_one])).const_mul (8 * π)) ?_
  filter_upwards [regime h, Ncnt_lower h, h.ab_range] with T ⟨hT, hl, _, hL, _, _, _, _⟩ hN ⟨hb2, hba, _, _⟩
  have hπ := Real.pi_pos; have hT0 : 0 < T := by linarith
  have hs : Real.sqrt (P.X T) ≤ T ^ (P.lam / 2 - 1) * T := by
    rw [rpow_half_sub_one_mul hT0]; exact sqrt_X_le_rpow P h.lam_pos hT0
  have hTl : T * l T ≤ 4 * π * D.Ncnt T := by rw [div_le_iff₀ (by positivity)] at hN; linarith
  have hN0 : 0 ≤ D.Ncnt T := le_trans (by positivity) hN
  have ha2 : 1 / 2 ≤ D.aT T := hb2.trans hba
  calc P.L T * Real.sqrt (P.X T) * l T ≤ T ^ (P.lam / 2 - 1) * P.L T * (T * l T) :=
        (by gcongr : _ ≤ P.L T * (T ^ (P.lam / 2 - 1) * T) * l T).trans_eq (by ring)
    _ ≤ 8 * π * T ^ (P.lam / 2 - 1) * ((1 / 2) * P.L T * D.Ncnt T) :=
        (by gcongr : _ ≤ T ^ (P.lam / 2 - 1) * P.L T * (4 * π * D.Ncnt T)).trans_eq (by ring)
    _ ≤ 8 * π * T ^ (P.lam / 2 - 1) * (D.aT T * P.L T * D.Ncnt T) := by gcongr

/-- the first form of [eq:tr2]: all §5 remainders collected into `O(R_T)`. -/
private lemma tr2_first : EvBound
    (fun T => D.trG2 T - (2 * π * D.bT T * P.L T * D.intMu2 T + T / π * D.sumL2g T)) (Rxi P) := by
  refine h.toTraceFactsSpec.tr2_first_of ?_
  filter_upwards [regime h] with T ⟨hT, hl, hlog, hL, hX, hLl, _, _⟩
  have hsX : Real.sqrt (P.X T) ≤ P.X T := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
  have hl2 : l T ^ 2 ≤ l T ^ 3 := by nlinarith
  have hM : P.L T * l T ^ 2 * P.X T ≤ Rxi P T := by
    rw [show P.L T * l T ^ 2 * P.X T = P.L T * l T ^ 2 * 1 * P.X T by ring]; unfold Rxi; gcongr; nlinarith
  have hL1 : P.L T * l T * P.X T ≤ P.L T * l T ^ 2 * P.X T := by
    rw [show P.L T * l T * P.X T = P.L T * (l T * 1) * P.X T by ring]; gcongr; nlinarith
  exact PrimeSide.tr2_dom_of hT hl hL hX hLl
    (by rw [show l T ^ 2 * Real.log (l T) = 1 * l T ^ 2 * Real.log (l T) * 1 by ring]; unfold Rxi; gcongr; nlinarith)
    (hL1.trans hM) hM (le_trans (by gcongr) hM) (le_trans (by rw [mul_right_comm]; exact hL1) hM)

/-- `M⋆ ≤ 4π · (TL/2π)(bℓ₁² + L²J)` and positivity of the main term, eventually. -/
private lemma Mstar_le : ∀ᶠ T in atTop,
    0 < Mstar P T ∧ Mstar P T ≤ 4 * π * mainTr2Xi P D.bT D.JT T := by
  filter_upwards [regime h, h.ab_range] with T ⟨hT, hl, _, hL, _, _, _, _⟩ ⟨hb2, _, _, hJ0⟩
  have hπ := Real.pi_pos
  refine ⟨by unfold Mstar; positivity, ?_⟩
  unfold Mstar mainTr2Xi
  rw [show 4 * π * (T * P.L T / (2 * π) * (D.bT T * ell1 T ^ 2 + P.L T ^ 2 * D.JT T))
      = T * P.L T * (2 * (D.bT T * ell1 T ^ 2 + P.L T ^ 2 * D.JT T)) by field_simp; ring]
  gcongr; nlinarith [pow_le_pow_left₀ (by linarith) (l_le_ell1 T) 2, mul_nonneg (sq_nonneg (P.L T)) hJ0, sq_nonneg (ell1 T)]

/-- **[eq:tr2]**: `tr G̃² ~ (TL/2π)(b ℓ₁² + L² J_T)`. -/
theorem tr2 : D.trG2 ~[atTop] mainTr2Xi P D.bT D.JT := by
  have oA : (fun T => D.trG2 T - (2 * π * D.bT T * P.L T * D.intMu2 T + T / π * D.sumL2g T)) =o[atTop] Mstar P := by
    refine evBound_isLittleO_of_le_mul (E := fun T => 2 * (l T ^ 2 * P.X T / T)) (tr2_first h)
      (by simpa using (tendsto_l_sq_mul_X_div P h.lam_pos h.lam_lt_one).const_mul 2) ?_
    filter_upwards [regime h] with T ⟨hT, hl, hlog, hL, hX, _, _, _⟩
    have hT0 : 0 < T := by linarith
    have hlogle : Real.log (l T) ≤ l T := Real.log_le_self (by linarith)
    unfold Rxi Mstar
    rw [show 2 * (l T ^ 2 * P.X T / T) * (T * P.L T * l T ^ 2) = P.L T * l T ^ 3 * l T * (2 * P.X T) by field_simp]
    gcongr; linarith
  have oB : (fun T => 2 * π * D.bT T * P.L T * (D.intMu2 T - T * ell1 T ^ 2 / (4 * π ^ 2))) =o[atTop] Mstar P := by
    obtain ⟨Cμ, hCμ, hμ⟩ := h.muints2.eventually_le
    refine isLittleO_of_le_mul (E := fun T => (2 * Cμ / π) * (l T ^ 2)⁻¹)
      (by simpa using tendsto_inv_l_sq.const_mul (2 * Cμ / π)) ?_
    filter_upwards [hμ, regime h, h.ab_range] with T hμ ⟨hT, hl, _, hL, _, _, _, hℓ2⟩ ⟨hb2, hba, ha1, _⟩
    have hπ := Real.pi_pos; have hb1 : D.bT T ≤ 1 := hba.trans ha1; have hb0 : 0 ≤ D.bT T := by linarith
    have hℓsq : ell1 T ^ 2 ≤ 4 * l T ^ 2 := by nlinarith [l_le_ell1 T]
    have hl0 : 0 < l T := by linarith
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * π * D.bT T * P.L T)]
    exact (((by gcongr : _ ≤ 2 * π * 1 * P.L T * (Cμ * (T * ell1 T ^ 2 / (4 * π ^ 2) / l T ^ 2))).trans_eq
      (by field_simp; ring)).trans (by gcongr : Cμ * T * P.L T * ell1 T ^ 2 / (2 * π * l T ^ 2) ≤
      Cμ * T * P.L T * (4 * l T ^ 2) / (2 * π * l T ^ 2))).trans_eq (by unfold Mstar; field_simp; ring)
  have oC : (fun T => T / π * (D.sumL2g T - P.L T ^ 3 / 2 * D.JT T)) =o[atTop] Mstar P :=
    isLittleO_iff.2 fun c hc => by
      have hπ := Real.pi_pos
      filter_upwards [h.sumJ (c * π) (by positivity), eventually_gt_atTop (0:ℝ), Mstar_le h] with T hS hT ⟨hM0, _⟩
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hM0, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ T / π)]
      exact (mul_le_mul_of_nonneg_left hS (by positivity)).trans_eq (by unfold Mstar; field_simp)
  have hbig : Mstar P =O[atTop] mainTr2Xi P D.bT D.JT :=
    IsBigO.of_bound (4 * π) <| (Mstar_le h).mono fun T ⟨h0, h1⟩ => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos h0]
      exact h1.trans (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  show (D.trG2 - mainTr2Xi P D.bT D.JT) =o[atTop] mainTr2Xi P D.bT D.JT
  refine (((oA.add oB).add oC).trans_isBigO hbig).congr' (Eventually.of_forall fun T => ?_) EventuallyEq.rfl
  have hπ : (π : ℝ) ≠ 0 := Real.pi_pos.ne'
  simp only [Pi.sub_apply, mainTr2Xi]; field_simp; ring

private lemma nonzeros : ∀ᶠ T in atTop, T ≠ 0 ∧ P.L T ≠ 0 ∧ ell1 T ≠ 0 ∧ D.aT T ≠ 0 ∧
    D.bT T * ell1 T ^ 2 + P.L T ^ 2 * D.JT T ≠ 0 ∧ T * ell1 T / (2 * π) ≠ 0 := by
  filter_upwards [regime h, h.ab_range] with T ⟨hT, hl, _, hL, _, _, _, _⟩ ⟨hb2, hba, _, hJ0⟩
  have hπ := Real.pi_pos
  have hℓ : 1 ≤ ell1 T := hl.trans (l_le_ell1 T)
  have hden : 0 < D.bT T * ell1 T ^ 2 + P.L T ^ 2 * D.JT T := by
    nlinarith [show 0 < D.bT T * ell1 T ^ 2 by positivity, mul_nonneg (sq_nonneg (P.L T)) hJ0]
  exact ⟨by linarith, by linarith, by linarith, by linarith, hden.ne', by positivity⟩

/-- **hat-units second moment**: `tr G̃²/(aL)² ~ cRatio(λ₁; a, b, J_T)⁻¹ · N`. -/
theorem frhat : (fun T => D.trG2 T / (D.aT T * P.L T) ^ 2)
    ~[atTop] (fun T => (ThmD.cRatio (P.lam1 T) (D.aT T) (D.bT T) (D.JT T))⁻¹ * D.Ncnt T) := by
  refine (((tr2 h).div IsEquivalent.refl).congr_right ?_).trans
    (IsEquivalent.refl.mul (isEquivalent_Ncnt h).symm)
  filter_upwards [nonzeros h] with T ⟨_, hL, hℓ, ha, _, _⟩
  exact frhat_identity T (P.L T) (ell1 T) (D.aT T) (D.bT T) (D.JT T) hL hℓ ha

/-- **The ξ′ two-trace package, assembled** (statement declared in Interface.lean). -/
theorem tracesBoundsXi_of_factsXi : TracesBoundsXi P D.aT D.bT D.JT D.trG D.trG2 D.Ncnt where
  tr1' := tr1' h
  tr2 := tr2 h
  frhat := frhat h

end Assembly

/-! ## From the trace package to the δ-form hat-unit moments (the shape of `CoeffMoments`)

With `tr M̂ᵀ = tr G̃/(aL)` and `‖M̂ᵀ‖²_F = tr G̃²/(aL)²`, and the window limit `cRatio(λ₁; a_T, b_T, J_T) → c∞ > 0`
(XiPrime/Window.lean), the package gives: for every δ > 0, eventually
`(1−δ)N ≤ tr G̃/(aL) ≤ (1+δ)N` and `tr G̃²/(aL)² ≤ (c∞⁻¹ + δ) N`. -/

section Moments
variable {P : Params} {aT bT JT trG trG2 Ncnt : ℝ → ℝ}

theorem moments_trace (h : TracesBoundsXi P aT bT JT trG trG2 Ncnt)
    (hN0 : ∀ᶠ T in atTop, 0 ≤ Ncnt T) (haL : ∀ᶠ T in atTop, aT T * P.L T ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, (1 - δ) * Ncnt T ≤ trG T / (aT T * P.L T) ∧
      trG T / (aT T * P.L T) ≤ (1 + δ) * Ncnt T := by
  have h1 : (fun T => trG T / (aT T * P.L T)) ~[atTop] Ncnt :=
    (h.tr1'.div (IsEquivalent.refl (u := fun T => aT T * P.L T) (l := atTop))).congr_right
      (haL.mono fun _ hT => mul_div_cancel_left₀ _ hT)
  exact (eventually_abs_sub_le_of_isEquivalent h1 hN0 hδ).mono fun _ hT =>
    ⟨by nlinarith [(abs_le.mp hT).1], by nlinarith [(abs_le.mp hT).2]⟩

theorem moments_frob (h : TracesBoundsXi P aT bT JT trG trG2 Ncnt)
    (hN0 : ∀ᶠ T in atTop, 0 ≤ Ncnt T) {c : ℝ} (hc0 : 0 < c)
    (hc : Tendsto (fun T => ThmD.cRatio (P.lam1 T) (aT T) (bT T) (JT T)) atTop (𝓝 c))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ T in atTop, trG2 T / (aT T * P.L T) ^ 2 ≤ (c⁻¹ + δ) * Ncnt T := by
  have hcc : (fun T => (ThmD.cRatio (P.lam1 T) (aT T) (bT T) (JT T))⁻¹) ~[atTop] (fun _ => c⁻¹) :=
    (isEquivalent_const_iff_tendsto (inv_ne_zero hc0.ne')).2 (hc.inv₀ hc0.ne')
  have h1 : (fun T => trG2 T / (aT T * P.L T) ^ 2) ~[atTop] (fun T => c⁻¹ * Ncnt T) := by
    simpa [Pi.mul_def] using h.frhat.trans (hcc.mul (IsEquivalent.refl (u := Ncnt) (l := atTop)))
  exact (eventually_abs_sub_le_of_isEquivalent h1
    (hN0.mono fun _ hT => mul_nonneg (inv_pos.2 hc0).le hT) (mul_pos hδ hc0)).mono fun T hT => by
      nlinarith [(abs_le.mp hT).2, show δ * c * (c⁻¹ * Ncnt T) = δ * Ncnt T by field_simp]

end Moments

end XiPrime
end Zeta23
