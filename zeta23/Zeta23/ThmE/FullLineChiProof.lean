/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Zeta23.ThmE.FullLineChi
import Zeta23.WeilEF.FullLine
import Zeta23.ThmE.FoldChi
import Zeta23.ThmE.GammaSideChi
import Zeta23.ThmE.GammaFactsChiProof

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory Real Set Topology Filter DirichletCharacter
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace ThmE

open Zeta23.WeilEF

/-! ## ψ growth on the wide strip 1/4 ≤ re ≤ 2 (digamma_growth_strip with the rectangle
widened — needed for ψ((s+κ)/2) with re s ≤ 3/2, κ ≤ 1) -/

theorem digamma_growth_wide : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 2 →
    ‖Complex.digamma s‖ ≤ C * Real.log (2 + |s.im|) :=
  Zeta23.WeilEF.digamma_growth_wide


/-! ## The archimedean log-derivative G_{q,κ} := logDeriv (s ↦ q^{s/2} Γℝ(s+κ)) -/

/-- parity bookkeeping:
gammaFactor χ = Γℝ(· + κ) for κ = 0 (even) or 1 (odd). -/
lemma exists_parity' {N : ℕ} (χ : DirichletCharacter ℂ N) :
    ∃ κ : ℕ, κ ≤ 1 ∧ ∀ s, gammaFactor χ s = Complex.Gammaℝ (s + κ) := by
  rcases χ.even_or_odd with he | ho
  · exact ⟨0, by norm_num, fun s => by rw [he.gammaFactor_def]; norm_num⟩
  · exact ⟨1, le_rfl, fun s => by rw [ho.gammaFactor_def]; norm_num⟩

section Arch

variable (q : ℕ) [NeZero q] (κ : ℕ)

/-- growth of `logDeriv (archChi q κ)` on 1/2 ≤ re ≤ 3/2 (κ ≤ 1). -/
theorem norm_logDeriv_archChi_le (hκ : κ ≤ 1) : ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 2 →
    ‖logDeriv (archChi q κ) (σ + t * I)‖ ≤ C * Real.log (2 + |t|) := by
  obtain ⟨C, hC, hψ⟩ := digamma_growth_wide
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set A : ℝ := Real.log q / 2 + Real.log Real.pi / 2 with hA
  have hA0 : 0 ≤ A := by
    have h1 : 0 ≤ Real.log q := Real.log_natCast_nonneg q
    have h2 : 0 ≤ Real.log Real.pi := Real.log_nonneg (by linarith [Real.pi_gt_three])
    positivity
  refine ⟨A / Real.log 2 + C, by positivity, fun σ t h1 h2 => ?_⟩
  have hre : 0 < ((σ : ℂ) + t * I).re := by simp; linarith
  rw [logDeriv_archChi q κ hre]
  have hκ0 : (0:ℝ) ≤ κ := Nat.cast_nonneg κ
  have hκ1 : (κ:ℝ) ≤ 1 := by exact_mod_cast hκ
  have hw1 : 1 / 4 ≤ ((((σ : ℂ) + t * I) + κ) / 2).re := by simp; linarith
  have hw2 : ((((σ : ℂ) + t * I) + κ) / 2).re ≤ 2 := by simp; linarith
  have hψb := hψ _ hw1 hw2
  have him : |((((σ : ℂ) + t * I) + κ) / 2).im| = |t| / 2 := by simp [abs_div]
  rw [him] at hψb
  have hlogmono : Real.log (2 + |t| / 2) ≤ Real.log (2 + |t|) :=
    Real.log_le_log (by positivity) (by linarith [abs_nonneg t])
  have hlog2le : Real.log 2 ≤ Real.log (2 + |t|) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hlogpos : 0 ≤ Real.log (2 + |t|) := le_trans hlog2.le hlog2le
  have hn1 : ‖(Real.log q : ℂ) / 2‖ = Real.log q / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg q)]
    simp
  have hn2 : ‖-(Real.log Real.pi : ℂ) / 2‖ = Real.log Real.pi / 2 := by
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three]))]
    simp
  have hn3 : ‖(1/2 : ℂ) * Complex.digamma ((((σ : ℂ) + t * I) + κ) / 2)‖
      ≤ (1/2) * (C * Real.log (2 + |t|)) := by
    rw [norm_mul, show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
    exact mul_le_mul_of_nonneg_left (hψb.trans (mul_le_mul_of_nonneg_left hlogmono hC.le)) (by norm_num)
  calc ‖(Real.log q : ℂ) / 2 + (-(Real.log Real.pi : ℂ) / 2
        + (1/2 : ℂ) * Complex.digamma ((((σ : ℂ) + t * I) + κ) / 2))‖
      ≤ ‖(Real.log q : ℂ) / 2‖ + (‖-(Real.log Real.pi : ℂ) / 2‖
        + ‖(1/2 : ℂ) * Complex.digamma ((((σ : ℂ) + t * I) + κ) / 2)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ A + C * Real.log (2 + |t|) := by rw [hn1, hn2, hA]; nlinarith
    _ ≤ (A / Real.log 2 + C) * Real.log (2 + |t|) := by
        rw [add_mul]
        have : A ≤ A / Real.log 2 * Real.log (2 + |t|) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
          exact mul_le_mul_of_nonneg_left hlog2le hA0
        linarith

/-- `logDeriv (archChi q κ)` is complex-differentiable on re > 0. -/
theorem differentiableAt_logDeriv_archChi {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (logDeriv (archChi q κ)) s :=
  (logDeriv_archChi_differentiableOn q κ s hs).differentiableAt (Zeta23.RvM.isOpen_rightHalfPlane.mem_nhds hs)

/-- **the critical-line bracket**: G(1/2+it) + G(1/2−it) = 2π·μ_{κ,q}(t). -/
theorem archChi_bracket (hκ : κ ≤ 1) (hq : 1 ≤ q) (t : ℝ) :
    logDeriv (archChi q κ) (1/2 + t * I) + logDeriv (archChi q κ) (1/2 - t * I)
      = ((2 * Real.pi * muq κ q t : ℝ) : ℂ) := by
  have hp : 0 < ((1:ℂ)/2 + t * I).re := by simp
  have hm : 0 < ((1:ℂ)/2 - t * I).re := by simp
  rw [logDeriv_archChi q κ hp, logDeriv_archChi q κ hm]
  set w : ℂ := ((GammaChi.absc κ : ℝ) : ℂ) + Complex.I * ((t / 2 : ℝ) : ℂ) with hw
  have e1 : ((1:ℂ)/2 + t * I + κ) / 2 = w := by
    rw [hw]; unfold GammaChi.absc; push_cast; ring
  have e2 : ((1:ℂ)/2 - t * I + κ) / 2 = starRingEnd ℂ w := by
    have : starRingEnd ℂ w = ((GammaChi.absc κ : ℝ) : ℂ) - Complex.I * ((t / 2 : ℝ) : ℂ) := by
      rw [hw]; simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [this]; unfold GammaChi.absc; push_cast; ring
  have hwZ : w ∈ Complex.integerComplement := GammaChi.arg_mem hκ (t / 2)
  rw [e1, e2, Zeta23.WeilEF.digamma_conj hwZ]
  have hre : (1/2 : ℂ) * Complex.digamma w + (1/2 : ℂ) * starRingEnd ℂ (Complex.digamma w)
      = ((Complex.digamma w).re : ℂ) := by
    rw [← mul_add, Complex.add_conj]; push_cast; ring
  have hq0 : (0:ℝ) < q := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hq)
  have hlog : Real.log (q / Real.pi) = Real.log q - Real.log Real.pi :=
    Real.log_div hq0.ne' Real.pi_pos.ne'
  have hμ : 2 * Real.pi * muq κ q t = (Complex.digamma w).re + (Real.log q - Real.log Real.pi) := by
    rw [GammaChi.muq_eq, hlog, ← hw]
    field_simp
  rw [hμ]
  push_cast
  linear_combination hre

end Arch

/-! ## Majorant pack for L(s,χ) and the arch factor -/

section MajorantsChi

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- **L'/L(χ) is bounded on vertical lines to the right of 1** (by Σ Λ(n) n^{−c}). -/
theorem norm_logDeriv_L_le_of_one_lt_re (hχ1 : χ ≠ 1) {c : ℝ} (hc1 : 1 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖logDeriv χ.LFunction ((c : ℂ) + t * I)‖ ≤ M := by
  have hre : ∀ t : ℝ, ((c : ℂ) + t * I).re = c := fun t => by simp
  -- majorant series Σ Λ(n) n^{-c}
  have hs : LSeriesSummable (fun n => (Λ n : ℂ)) (c : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hc1)
  have hns : Summable (fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) (c : ℂ) n‖) :=
    summable_norm_iff.mpr hs
  refine ⟨∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) (c : ℂ) n‖,
    tsum_nonneg fun _ => norm_nonneg _, fun t => ?_⟩
  have hre1 : 1 < ((c : ℂ) + t * I).re := by rw [hre]; exact hc1
  have h1 : logDeriv χ.LFunction ((c : ℂ) + t * I)
      = -LSeries (fun n => (χ n : ℂ) * (Λ n : ℂ)) ((c : ℂ) + t * I) := by
    rw [← neg_logDeriv_LFunction_eq hχ1 hre1]; ring
  have hle : ∀ n : ℕ, ‖LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) ((c : ℂ) + t * I) n‖
      ≤ ‖LSeries.term (fun n => (Λ n : ℂ)) (c : ℂ) n‖ := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div, norm_mul,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), hre, Complex.ofReal_re]
      have hχb := DirichletCharacter.norm_le_one χ (n : ZMod q)
      have hΛ : 0 ≤ ‖((Λ n : ℝ) : ℂ)‖ := norm_nonneg _
      have hrp : (0:ℝ) < (n:ℝ) ^ c := by positivity
      apply div_le_div_of_nonneg_right _ hrp.le
      calc ‖(χ (n : ZMod q) : ℂ)‖ * ‖((Λ n : ℝ) : ℂ)‖ ≤ 1 * ‖((Λ n : ℝ) : ℂ)‖ := by gcongr
        _ = _ := one_mul _
  have hsum' : Summable (fun n : ℕ => ‖LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) ((c : ℂ) + t * I) n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hns
  rw [h1, norm_neg, LSeries]
  exact (norm_tsum_le_tsum_norm hsum').trans (Summable.tsum_le_tsum hle hsum' hns)

/-- `t ↦ L'/L(χ)(c+it)` is continuous for c > 1 (χ ≠ 1). -/
theorem continuous_logDeriv_L_line (hχ1 : χ ≠ 1) {c : ℝ} (hc1 : 1 < c) :
    Continuous (fun t : ℝ => logDeriv χ.LFunction ((c : ℂ) + t * I)) := by
  have hline : Continuous (fun t : ℝ => ((c : ℂ) + t * I)) := by fun_prop
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hre1 : 1 < ((c : ℂ) + t * I).re := by simp; linarith
  have hL : χ.LFunction ((c : ℂ) + t * I) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) hre1.le
  have han : AnalyticAt ℂ χ.LFunction ((c : ℂ) + t * I) :=
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt _
  have : ContinuousAt (fun s => deriv χ.LFunction s / χ.LFunction s) ((c : ℂ) + t * I) :=
    han.deriv.continuousAt.div han.continuousAt hL
  show ContinuousAt ((fun s => deriv χ.LFunction s / χ.LFunction s) ∘ (fun t : ℝ => (c : ℂ) + t * I)) t
  exact ContinuousAt.comp this hline.continuousAt

/-- generic: continuous `φ` with `‖φ t‖ ≤ C/(1+t²)` times `L'/L(χ)(c+it)` is integrable. -/
theorem integrable_mul_logDeriv_L_of_decay (hχ1 : χ ≠ 1) {φ : ℝ → ℂ} (hφc : Continuous φ) {C : ℝ}
    (hφ : ∀ t, ‖φ t‖ ≤ C / (1 + t ^ 2)) {c : ℝ} (hc1 : 1 < c) :
    Integrable (fun t : ℝ => φ t * logDeriv χ.LFunction ((c : ℂ) + t * I)) := by
  obtain ⟨_, _, hM⟩ := norm_logDeriv_L_le_of_one_lt_re hχ1 hc1
  exact integrable_decay_mul_bdd hφc (continuous_logDeriv_L_line hχ1 hc1) hφ hM

/-- **Integrability of `H(c+it)·L'/L(χ)(c+it)`** on re = c ∈ (1, 3/2] (`hintL`). -/
theorem integrable_Hfn_mul_logDeriv_L (hχ1 : χ ≠ 1) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    Integrable (fun t : ℝ => Hfn k ((c : ℂ) + t * I) * logDeriv χ.LFunction ((c : ℂ) + t * I)) := by
  obtain ⟨C, _, hC⟩ := norm_Hfn_le hk hkc
  exact integrable_mul_logDeriv_L_of_decay hχ1 (continuous_Hfn_line hk hkc c)
    (fun t => hC c t (by linarith) (by linarith)) hc1

/-- generic: continuous `φ` with `‖φ t‖ ≤ C/(1+t²)` times `logDeriv (archChi q κ)(σ+it)`,
`1/2 ≤ σ ≤ 3/2`, `κ ≤ 1`, is integrable. -/
theorem integrable_mul_logDeriv_archChi_of_decay (κ : ℕ) (hκ : κ ≤ 1) {φ : ℝ → ℂ}
    (hφc : Continuous φ) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t, ‖φ t‖ ≤ C / (1 + t ^ 2))
    {σ : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 2) :
    Integrable (fun t : ℝ => φ t * logDeriv (archChi q κ) ((σ : ℂ) + t * I)) := by
  obtain ⟨CG, hCG, hGb⟩ := norm_logDeriv_archChi_le q κ hκ
  have hGc : Continuous (fun t : ℝ => logDeriv (archChi q κ) ((σ : ℂ) + t * I)) :=
    continuous_iff_continuousAt.mpr fun t =>
      ContinuousAt.comp (differentiableAt_logDeriv_archChi q κ (by simp; linarith)).continuousAt
        (by fun_prop : Continuous fun t : ℝ => (σ : ℂ) + t * I).continuousAt
  exact integrable_decay_mul_log hφc hGc hC0 hC hCG.le (fun t => hGb σ t hσ1 hσ2)

omit [NeZero q] in
/-- gammaFactor in terms of the parity: `gammaFactor χ s = Γℝ(s + parity χ)`. -/
theorem gammaFactor_eq_parity (χ : DirichletCharacter ℂ q) (s : ℂ) :
    gammaFactor χ s = Complex.Gammaℝ (s + parity χ) := by
  unfold parity
  by_cases h : χ.Even
  · rw [h.gammaFactor_def, if_pos h]; norm_num
  · have ho : χ.Odd := (χ.even_or_odd.resolve_left h)
    rw [ho.gammaFactor_def, if_neg h]; norm_num

omit [NeZero q] in
theorem parity_le_one' (χ : DirichletCharacter ℂ q) : parity χ ≤ 1 := by
  unfold parity; split_ifs <;> norm_num

/-- **Λ_sym'/Λ_sym − L'/L = logDeriv (archChi q (parity χ))** on re s > 0, L(s,χ) ≠ 0. -/
theorem logDeriv_completedLSym_sub_L (hq : 1 < q) (hχ1 : χ ≠ 1) {s : ℂ} (hre : 0 < s.re)
    (hL : χ.LFunction s ≠ 0) :
    logDeriv (completedLSym χ) s - logDeriv χ.LFunction s = logDeriv (archChi q (parity χ)) s := by
  rw [logDeriv_completedLSym_split hq hχ1 hre hL]
  have hfun : (fun z => (q : ℂ) ^ (z / 2) * gammaFactor χ z) = archChi q (parity χ) := by
    funext z; rw [gammaFactor_eq_parity]; rfl
  rw [hfun]; ring

/-- the arch difference is the same for χ and χ⁻¹ (equal gammaFactor) — `harchdiff`. -/
theorem logDeriv_completedLSym_sub_L_inv (hq : 1 < q) (hχ1 : χ ≠ 1) (hχ1' : χ⁻¹ ≠ 1) {s : ℂ}
    (hre : 0 < s.re) (hL : χ.LFunction s ≠ 0) (hL' : χ⁻¹.LFunction s ≠ 0) :
    logDeriv (completedLSym χ⁻¹) s - logDeriv χ⁻¹.LFunction s
      = logDeriv (completedLSym χ) s - logDeriv χ.LFunction s := by
  rw [logDeriv_completedLSym_split hq hχ1 hre hL, logDeriv_completedLSym_split hq hχ1' hre hL',
    gammaFactor_inv]
  ring

/-- **Integrability of `(H₁+H₂)·(Λ_sym'/Λ_sym − L'/L)`** on the c-line (`hintΓ`). -/
theorem integrable_Hsum_mul_archDiff (hq : 1 < q) (hχ1 : χ ≠ 1) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    Integrable (fun t : ℝ => (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
      * (logDeriv (completedLSym χ) ((c : ℂ) + t * I) - logDeriv χ.LFunction ((c : ℂ) + t * I))) := by
  obtain ⟨C, hC0, hC⟩ := norm_Hfn_le hk hkc
  set φ : ℝ → ℂ := fun t => Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I) with hφ
  have hφc : Continuous φ := by
    refine (continuous_Hfn_line hk hkc c).add ?_
    have h := continuous_Hfn_line hk hkc (1 - c)
    have : (fun t : ℝ => Hfn k (1 - c - t * I))
        = (fun t : ℝ => Hfn k (((1 - c : ℝ) : ℂ) + t * I)) ∘ fun t : ℝ => -t := by
      funext t; simp only [Function.comp_apply, one_sub_cast]
    rw [this]; exact h.comp continuous_neg
  have hφb : ∀ t, ‖φ t‖ ≤ (2 * C) / (1 + t ^ 2) := by
    intro t
    have h1 := hC c t (by linarith) (by linarith)
    have h2 := hC (1 - c) (-t) (by linarith) (by linarith)
    rw [← one_sub_cast, neg_sq] at h2
    calc ‖φ t‖ ≤ ‖Hfn k ((c : ℂ) + t * I)‖ + ‖Hfn k (1 - c - t * I)‖ := norm_add_le _ _
      _ ≤ C / (1 + t ^ 2) + C / (1 + t ^ 2) := add_le_add h1 h2
      _ = (2 * C) / (1 + t ^ 2) := by ring
  have hI := integrable_mul_logDeriv_archChi_of_decay (q := q) (parity χ) (parity_le_one' χ) hφc
    (by positivity) hφb (by linarith : (1:ℝ)/2 ≤ c) hc2
  refine hI.congr (Eventually.of_forall fun t => ?_)
  have hre : 0 < ((c : ℂ) + t * I).re := by simp; linarith
  have hL : χ.LFunction ((c : ℂ) + t * I) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by simp; linarith)
  simp only [hφ]
  rw [logDeriv_completedLSym_sub_L hq hχ1 hre hL]

end MajorantsChi

/-! ## The archimedean line shift -/

section LineShift

/-- **G-generic archimedean line shift** (delegates to `Zeta23.WeilEF.line_shift_generic`). -/
theorem line_shift_generic {G : ℂ → ℂ} (hGd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ G s)
    (hGgrowth : ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 2 →
      ‖G (σ + t * I)‖ ≤ C * Real.log (2 + |t|))
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3/2) :
    ∫ t : ℝ, (Hfn k (c + t * I) + Hfn k (1 - c - t * I)) * G (c + t * I)
      = ∫ t : ℝ, paperFT k t * (G (1/2 + t * I) + G (1/2 - t * I)) :=
  Zeta23.WeilEF.line_shift_generic hGd hGgrowth hk hkc hc1 hc2


variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- **gamma_line_shift_chi**: the (Λ_sym'/Λ_sym − L'/L)-part of the
two vertical lines shifts to the critical line where the bracket is 2π·μ_χ. -/
theorem gamma_line_shift_chi' (hq : 1 < q) (hprim : χ.IsPrimitive)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3/2) :
    ∫ t : ℝ, (Hfn k ((c:ℝ) + t * I) + Hfn k (1 - c - t * I))
        * (logDeriv (completedLSym χ) (((c:ℝ):ℂ) + t * I)
          - logDeriv χ.LFunction (((c:ℝ):ℂ) + t * I))
      = ∫ t : ℝ, paperFT k t * ((2 * Real.pi * muq (parity χ) q t : ℝ) : ℂ) := by
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq hprim
  -- rewrite the integrand as (H₁+H₂)·G, G := logDeriv (archChi q (parity χ))
  have hpt : ∀ t : ℝ, logDeriv (completedLSym χ) (((c:ℝ):ℂ) + t * I)
        - logDeriv χ.LFunction (((c:ℝ):ℂ) + t * I)
      = logDeriv (archChi q (parity χ)) (((c:ℝ):ℂ) + t * I) := by
    intro t
    have hre : 0 < ((((c:ℝ)):ℂ) + t * I).re := by simp; linarith
    exact logDeriv_completedLSym_sub_L hq hχ1 hre
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by simp; linarith))
  simp_rw [hpt]
  rw [line_shift_generic (fun s hs => differentiableAt_logDeriv_archChi q (parity χ) hs)
    (norm_logDeriv_archChi_le q (parity χ) (parity_le_one' χ)) hk hkc hc1 hc2]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [archChi_bracket q (parity χ) (parity_le_one' χ) hq.le t]

end LineShift

end ThmE
end Zeta23
