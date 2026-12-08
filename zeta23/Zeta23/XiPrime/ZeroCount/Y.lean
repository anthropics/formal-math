/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ZeroCount/Y.lean — analytic estimates for Y := ξ′/Γℝ.

Y (Zeta23.XiPrime.Yfn, Seam.lean §3) is analytic on Re s > 0 with the zeros/multiplicities of ξ′.  Here:
  * Yfn_growth      : ‖Y(s)‖ ≤ C·|Im s|⁴ on 1/8 ≤ Re s ≤ 4, |Im s| ≥ 2  (closed form + ζ linear growth
                      Zeta23.RvM.zeta_growth + Cauchy estimate for ζ′ + vertical Stirling for ψ);
  * two_line_lower  : for |t| ≥ t₁:  3 ≤ Re (L + ζ′/ζ)(2+it)  and  1 ≤ ‖Y(2+it)‖
                      (Re ψ(1+it/2) ≥ log(|t|/2) − 4 from Zeta23.StirlingVert.digamma_stirling, against the
                      t-uniform bound ‖ζ′/ζ(2+it)‖ ≤ ‖ζ′(2)/ζ(2)‖, and ‖ζ(2+it)‖ ≥ 1/3).
These are exactly the two inputs (growth on a disc inside Re s > 0, lower bound at its centre 2+it) that
Jensen/Landau need; cf. Zeta23/RvM/LocalCount.lean and Zeta23/WeilEF/Landau.lean for ζ.
-/
import Zeta23.XiPrime.Seam
import Mathlib.Analysis.Complex.Liouville

open Complex Set Filter Topology Metric
open scoped ComplexConjugate

noncomputable section

namespace Zeta23
namespace XiPrime
namespace ZeroCount

/-! ### crude digamma bounds from vertical Stirling -/

private lemma log_pi_le_two : Real.log Real.pi ≤ 2 := by
  have h4 := Real.log_le_log Real.pi_pos Real.pi_lt_four.le
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h4; norm_num at h4
  linarith [Real.log_two_lt_d9]

private lemma norm_neg_log_pi_div_two_le_one : ‖-(Real.log Real.pi : ℂ) / 2‖ ≤ 1 := by
  rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.log_nonneg (by linarith [Real.pi_gt_three])), Complex.norm_ofNat]
  linarith [log_pi_le_two]

private lemma digamma_stirling_err_le_three {w : ℂ} (hw : 0 < w.re) (hw' : 1 ≤ |w.im|) :
    ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 := by
  have h := Zeta23.StirlingVert.digamma_stirling hw (by linarith)
  have him2 : 1 ≤ w.im ^ 2 := by have := sq_abs w.im; nlinarith [abs_nonneg w.im]
  exact h.trans ((div_le_iff₀ (by positivity)).mpr (by nlinarith))

private lemma norm_half_div_le_half {w : ℂ} (hw1 : 1 ≤ ‖w‖) : ‖(1 / 2 : ℂ) / w‖ ≤ 1 / 2 := by
  rw [norm_div, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, div_le_iff₀ (by linarith)]; nlinarith

private lemma norm_digamma_le_log_add {w : ℂ} (hw : 0 < w.re) (hw' : 1 ≤ |w.im|) :
    ‖Complex.digamma w‖ ≤ Real.log ‖w‖ + Real.pi + 7 / 2 := by
  have hw1 : 1 ≤ ‖w‖ := le_trans hw' (Complex.abs_im_le_norm w)
  have hlog : ‖Complex.log w‖ ≤ Real.log ‖w‖ + Real.pi := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
    rw [Complex.log_re, Complex.log_im, abs_of_nonneg (Real.log_nonneg hw1)] at h1
    linarith [Complex.abs_arg_le_pi w]
  have htri := (norm_sub_le (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w + Complex.log w)
    ((1 / 2 : ℂ) / w)).trans (add_le_add (norm_add_le _ _) le_rfl)
  rw [show Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w + Complex.log w - (1 / 2 : ℂ) / w
    = Complex.digamma w by ring] at htri
  linarith [digamma_stirling_err_le_three hw hw', norm_half_div_le_half hw1]

/-- ‖ψ(w)‖ ≤ ‖w‖ + 8 for Re w > 0, |Im w| ≥ 1. -/
lemma norm_digamma_le {w : ℂ} (hw : 0 < w.re) (hw' : 1 ≤ |w.im|) :
    ‖Complex.digamma w‖ ≤ ‖w‖ + 8 := by
  have hw1 : 1 ≤ ‖w‖ := le_trans hw' (Complex.abs_im_le_norm w)
  linarith [norm_digamma_le_log_add hw hw', Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < ‖w‖), Real.pi_lt_four]

/-- Re ψ(w) ≥ log |Im w| − 4 for Re w > 0, |Im w| ≥ 1. -/
lemma re_digamma_ge {w : ℂ} (hw : 0 < w.re) (hw' : 1 ≤ |w.im|) :
    Real.log |w.im| - 4 ≤ (Complex.digamma w).re := by
  have hw1 : 1 ≤ ‖w‖ := le_trans hw' (Complex.abs_im_le_norm w)
  have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans (digamma_stirling_err_le_three hw hw'))).1
  simp only [Complex.sub_re, Complex.add_re, Complex.log_re] at hre
  linarith [Real.log_le_log (by linarith) (Complex.abs_im_le_norm w),
    (Complex.re_le_norm _).trans (norm_half_div_le_half hw1)]

/-! ### growth of Y -/

/-- Cauchy estimate for ζ′ from the linear growth of ζ:  ‖ζ′(s)‖ ≤ 24·C_ζ·|Im s| for Re s ≥ 1/8, |Im s| ≥ 2. -/
lemma norm_deriv_zeta_le {C : ℝ} (hC : 0 < C)
    (hζ : ∀ s : ℂ, (1 / 16 : ℝ) ≤ s.re → 1 ≤ |s.im| → ‖riemannZeta s‖ ≤ C * |s.im|)
    {s : ℂ} (hre : 1 / 8 ≤ s.re) (him : 2 ≤ |s.im|) :
    ‖deriv riemannZeta s‖ ≤ 24 * C * |s.im| := by
  have hsph : ∀ z ∈ sphere s (1 / 16), ‖riemannZeta z‖ ≤ C * (|s.im| + 1) := fun z hz => by
    rw [mem_sphere, Complex.dist_eq] at hz
    have hre' := abs_le.mp (hz ▸ Complex.abs_re_le_norm (z - s))
    have him' := abs_le.mp (hz ▸ Complex.abs_im_le_norm (z - s))
    simp only [Complex.sub_re, Complex.sub_im] at hre' him'
    have h2 : 1 ≤ |z.im| := by
      rcases le_abs'.mp him with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    have h3 : |z.im| ≤ |s.im| + 1 := by linarith [abs_sub_abs_le_abs_sub z.im s.im, abs_le.mpr him']
    exact (hζ z (by linarith) h2).trans (mul_le_mul_of_nonneg_left h3 hC.le)
  have hdiff : DiffContOnCl ℂ riemannZeta (ball s (1 / 16)) :=
    DifferentiableOn.diffContOnCl fun z hz => by
      rw [closure_ball s (by norm_num)] at hz
      refine (differentiableAt_riemannZeta fun hz1 => ?_).differentiableWithinAt
      rw [mem_closedBall, Complex.dist_eq, hz1] at hz
      have h := (Complex.abs_im_le_norm _).trans hz; simp at h; linarith
  have key := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 16) hdiff hsph
  calc ‖deriv riemannZeta s‖ ≤ C * (|s.im| + 1) / (1 / 16) := key
    _ ≤ 24 * C * |s.im| := by ring_nf; nlinarith

private lemma norm_logDeriv_Gammaℝ_step {s : ℂ} (hre : 0 < s.re) :
    ‖logDeriv Gammaℝ s‖ ≤ 1 + 1 / 2 * ‖Complex.digamma (s / 2)‖ := by
  rw [Zeta23.RvM.logDeriv_Gammaℝ hre]
  refine (norm_add_le _ _).trans (add_le_add norm_neg_log_pi_div_two_le_one ?_)
  rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]

/-- ‖Γℝ′/Γℝ(s)‖ ≤ 4|Im s| for 0 < Re s ≤ 4, |Im s| ≥ 2 (crude). -/
lemma norm_logDeriv_Gammaℝ_le {s : ℂ} (hre : 0 < s.re) (hre' : s.re ≤ 4) (him : 2 ≤ |s.im|) :
    ‖logDeriv Gammaℝ s‖ ≤ 4 * |s.im| := by
  have hψ := norm_digamma_le (w := s / 2) (by simp; linarith)
    (by rw [Complex.div_ofNat_im, abs_div, abs_two]; linarith)
  have hs := Complex.norm_le_abs_re_add_abs_im s; rw [abs_of_pos hre] at hs
  rw [norm_div, Complex.norm_ofNat] at hψ
  linarith [norm_logDeriv_Gammaℝ_step hre]

/-- **Polynomial growth of Y**: ‖Y(s)‖ ≤ C·|Im s|⁴ for 1/8 ≤ Re s ≤ 4, |Im s| ≥ 2. -/
theorem Yfn_growth : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1 / 8 ≤ s.re → s.re ≤ 4 → 2 ≤ |s.im| →
    ‖Yfn s‖ ≤ C * |s.im| ^ 4 := by
  obtain ⟨Cζ, hCζ, hζb⟩ := Zeta23.RvM.zeta_growth (δ := 1 / 16) (by norm_num)
  refine ⟨100 * Cζ, by positivity, fun s hre hre' him => ?_⟩
  have hpos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h => by rw [h] at him; norm_num at him
  set t : ℝ := |s.im|
  have hns : ‖s‖ ≤ 3 * t := by
    have := Complex.norm_le_abs_re_add_abs_im s; rw [abs_of_pos hpos] at this; linarith
  have hns1 : ‖s - 1‖ ≤ 4 * t := (norm_sub_le _ _).trans (by simp; linarith)
  have hns12 : ‖s - 1 / 2‖ ≤ 4 * t :=
    (norm_sub_le _ _).trans (by rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]; linarith)
  have hpoly : ‖s * (s - 1) / 2‖ ≤ 6 * t ^ 2 := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith [mul_le_mul hns hns1 (norm_nonneg _) (by positivity)]
  have hζ : ‖riemannZeta s‖ ≤ Cζ * t := hζb s (by linarith) (by linarith)
  have hζ' : ‖deriv riemannZeta s‖ ≤ 24 * Cζ * t := norm_deriv_zeta_le hCζ hζb hre him
  have hL : ‖logDeriv Gammaℝ s‖ ≤ 4 * t := norm_logDeriv_Gammaℝ_le hpos hre' him
  rw [Yfn_eq hpos hs1]
  have hA : ‖(s - 1 / 2) * riemannZeta s‖ ≤ 4 * Cζ * t ^ 2 := by
    rw [norm_mul]; nlinarith [mul_le_mul hns12 hζ (norm_nonneg _) (by positivity)]
  have hB : ‖logDeriv Gammaℝ s * riemannZeta s + deriv riemannZeta s‖ ≤ 4 * Cζ * t ^ 2 + 24 * Cζ * t :=
    (norm_add_le _ _).trans (by rw [norm_mul]; nlinarith [mul_le_mul hL hζ (norm_nonneg _) (by positivity)])
  have hC : ‖s * (s - 1) / 2 * (logDeriv Gammaℝ s * riemannZeta s + deriv riemannZeta s)‖
      ≤ 6 * t ^ 2 * (4 * Cζ * t ^ 2 + 24 * Cζ * t) := by
    rw [norm_mul]; exact mul_le_mul hpoly hB (norm_nonneg _) (by positivity)
  have ht4 : t ^ 2 ≤ t ^ 4 / 4 := by nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ t ^ 2 - 4 by nlinarith)]
  have ht3 : t ^ 3 ≤ t ^ 4 / 2 := by
    nlinarith [mul_nonneg (pow_nonneg (by linarith : 0 ≤ t) 3) (show 0 ≤ t - 2 by linarith)]
  nlinarith [norm_add_le ((s - 1 / 2) * riemannZeta s)
    (s * (s - 1) / 2 * (logDeriv Gammaℝ s * riemannZeta s + deriv riemannZeta s)),
    mul_le_mul_of_nonneg_left ht4 hCζ.le, mul_le_mul_of_nonneg_left ht3 hCζ.le,
    mul_nonneg hCζ.le (pow_nonneg (abs_nonneg s.im) 4)]

/-- analyticity of Y on a closed disc of radius r < 2 about 2 + it. -/
theorem Yfn_analyticOnNhd_disc (t : ℝ) {r : ℝ} (hr : r < 2) :
    AnalyticOnNhd ℂ Yfn (closedBall (2 + t * I) r) :=
  Yfn_analyticOnNhd fun s hs => by
    rw [mem_closedBall, Complex.dist_eq] at hs
    have h := abs_le.mp ((Complex.abs_re_le_norm (s - (2 + t * I))).trans hs)
    simp at h; show 0 < s.re; linarith

/-! ### the line Re s = 2 -/

lemma two_line_ne_one (t : ℝ) : (2 : ℂ) + t * I ≠ 1 := fun h => by
  have := congrArg Complex.re h; simp at this
lemma zeta_two_line_ne_zero (t : ℝ) : riemannZeta (2 + t * I) ≠ 0 :=
  riemannZeta_ne_zero_of_one_lt_re (by simp)

/-- t-uniform bound for ζ′/ζ on Re s = 2: ‖ζ′/ζ(2+it)‖ ≤ ‖ζ′(2)/ζ(2)‖. -/
lemma norm_logDeriv_zeta_two_le (t : ℝ) :
    ‖logDeriv riemannZeta (2 + t * I)‖ ≤ ‖deriv riemannZeta 2 / riemannZeta 2‖ := by
  have h := dlog_riemannZeta_bdd_on_vertical_lines_generalized 2 2 t (by norm_num) le_rfl
  rw [neg_div, norm_neg, show ((2 : ℝ) : ℂ) = 2 by norm_num] at h
  rwa [logDeriv_apply]

/-- Re L(2+it) ≥ ½ log(|t|/2) − 3 for |t| ≥ 2. -/
lemma re_Lfn_two_ge {t : ℝ} (ht : 2 ≤ |t|) :
    (1 / 2) * Real.log (|t| / 2) - 3 ≤ (Lfn (2 + t * I)).re := by
  rw [Lfn_eq_digamma (by simp : (0 : ℝ) < ((2 : ℂ) + t * I).re)]
  have hwim : (((2 : ℂ) + t * I) / 2).im = t / 2 := by simp
  have hψ := re_digamma_ge (w := ((2 : ℂ) + t * I) / 2) (by simp) (by rw [hwim, abs_div, abs_two]; linarith)
  rw [hwim, abs_div, abs_two] at hψ
  have h1 : 0 ≤ (1 / ((2 : ℂ) + t * I)).re := by rw [one_div, Complex.inv_re]; exact div_nonneg (by simp) (Complex.normSq_nonneg _)
  have h2 : 0 ≤ (1 / ((2 : ℂ) + t * I - 1)).re := by rw [one_div, Complex.inv_re]; exact div_nonneg (by norm_num) (Complex.normSq_nonneg _)
  simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.ofReal_re,
    show ((1 / 2 : ℂ) * Complex.digamma (((2 : ℂ) + t * I) / 2)).re
      = (1 / 2) * (Complex.digamma (((2 : ℂ) + t * I) / 2)).re by rw [Complex.mul_re]; simp]
  linarith [log_pi_le_two]

/-- **Lower bounds on the line Re s = 2, far up**: there is t₁ ≥ 2 such that for |t| ≥ t₁,
  3 ≤ Re (L + ζ′/ζ)(2+it)   and   1 ≤ ‖Y(2+it)‖. -/
theorem two_line_lower : ∃ t₁ : ℝ, 2 ≤ t₁ ∧ ∀ t : ℝ, t₁ ≤ |t| →
    3 ≤ (Lfn (2 + t * I) + logDeriv riemannZeta (2 + t * I)).re ∧ 1 ≤ ‖Yfn (2 + t * I)‖ := by
  set K : ℝ := ‖deriv riemannZeta 2 / riemannZeta 2‖
  have hexp1 : 1 ≤ Real.exp (12 + 2 * K) := Real.one_le_exp (by positivity)
  refine ⟨2 * Real.exp (12 + 2 * K), by linarith, fun t ht => ?_⟩
  have hlog : 12 + 2 * K ≤ Real.log (|t| / 2) := (Real.le_log_iff_exp_le (by linarith : (0 : ℝ) < |t| / 2)).mpr (by linarith)
  have hζζ : -K ≤ (logDeriv riemannZeta (2 + t * I)).re := by
    linarith [(abs_le.mp (Complex.abs_re_le_norm (logDeriv riemannZeta (2 + t * I)))).1,
      norm_logDeriv_zeta_two_le t]
  have hG : 3 ≤ (Lfn (2 + t * I) + logDeriv riemannZeta (2 + t * I)).re := by
    rw [Complex.add_re]; linarith [re_Lfn_two_ge (by linarith : 2 ≤ |t|)]
  refine ⟨hG, ?_⟩
  rw [Yfn_eq_factor (by simp : (0 : ℝ) < ((2 : ℂ) + t * I).re) (two_line_ne_one t) (zeta_two_line_ne_zero t),
    norm_mul, norm_mul]
  have hp : 1 ≤ ‖((2 : ℂ) + t * I) * ((2 : ℂ) + t * I - 1) / 2‖ := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have ha : 2 ≤ ‖(2 : ℂ) + t * I‖ := by simpa using Complex.abs_re_le_norm ((2 : ℂ) + t * I)
    have hb : 1 ≤ ‖(2 : ℂ) + t * I - 1‖ := by
      have := Complex.abs_re_le_norm ((2 : ℂ) + t * I - 1); simp at this; norm_num at this; exact this
    nlinarith [norm_nonneg ((2 : ℂ) + t * I - 1)]
  have hz : (1 / 3 : ℝ) ≤ ‖riemannZeta (2 + t * I)‖ := Zeta23.RvM.zeta_lower_bound_two t
  have hGn : 3 ≤ ‖Lfn (2 + t * I) + logDeriv riemannZeta (2 + t * I)‖ := hG.trans (Complex.re_le_norm _)
  calc (1 : ℝ) = 1 * (1 / 3) * 3 := by norm_num
    _ ≤ _ := by gcongr

/-! ### ‖Γℝ′/Γℝ‖ ≪ log (second-order Stirling) -/

/-- ‖Γℝ′/Γℝ(s)‖ ≤ log(|Im s|+3) + 5 for 0 < Re s ≤ 4, |Im s| ≥ 2. -/
lemma norm_logDeriv_Gammaℝ_le_log {s : ℂ} (hre : 0 < s.re) (hre' : s.re ≤ 4) (him : 2 ≤ |s.im|) :
    ‖logDeriv Gammaℝ s‖ ≤ Real.log (|s.im| + 3) + 5 := by
  have hw' : 1 ≤ |(s / 2).im| := by rw [Complex.div_ofNat_im, abs_div, abs_two]; linarith
  have hw1 : 1 ≤ ‖s / 2‖ := hw'.trans (Complex.abs_im_le_norm _)
  have hwle : ‖s / 2‖ ≤ |s.im| + 3 := by
    rw [norm_div, Complex.norm_ofNat]
    have := Complex.norm_le_abs_re_add_abs_im s; rw [abs_of_pos hre] at this; linarith
  have hψ := norm_digamma_le_log_add (w := s / 2) (by simp; linarith) hw'
  have hlogle := Real.log_le_log (by linarith : (0 : ℝ) < ‖s / 2‖) hwle
  have hlog0 := Real.log_nonneg (by linarith [abs_nonneg s.im] : (1 : ℝ) ≤ |s.im| + 3)
  nlinarith [norm_logDeriv_Gammaℝ_step hre, Real.pi_lt_four]

end ZeroCount
end XiPrime
end Zeta23
