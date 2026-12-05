/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/FullLine.lean — ζ-specific majorants, horizontal nonvanishing, and vertical-side
folding on top of `Zeta23.WeilEF.GenericEF`.
-/
import Zeta23.WeilEF.Contour

noncomputable section

namespace Zeta23
namespace WeilEF

open Complex Topology Filter Set MeasureTheory
open scoped ArithmeticFunction

/-! ## ζ and Γℝ vertical-line majorants -/

section Majorants

/-- **ζ'/ζ is bounded on vertical lines to the right of 1**: `‖ζ'/ζ(c+it)‖ ≤ Σ Λ(n) n^{−c}`. -/
theorem norm_logDeriv_zeta_le_of_one_lt_re {c : ℝ} (hc1 : 1 < c) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, ‖logDeriv riemannZeta ((c : ℂ) + t * I)‖ ≤ M := by
  have hre : ∀ t : ℝ, ((c : ℂ) + t * I).re = c := fun t => by simp
  have hsum : Summable (fun n : ℕ => ‖LSeries.term (fun n => (Λ n : ℂ)) (c : ℂ) n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc1))
  refine ⟨∑' n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) (c : ℂ) n‖,
    tsum_nonneg fun _ => norm_nonneg _, fun t => ?_⟩
  have h1 : logDeriv riemannZeta ((c : ℂ) + t * I) = -LSeries (fun n => (Λ n : ℂ)) ((c : ℂ) + t * I) := by
    have h2 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by rw [hre t]; exact hc1)
    rw [logDeriv, Pi.div_apply, h2]; ring
  have hnorm : ∀ n : ℕ, ‖LSeries.term (fun n => (Λ n : ℂ)) ((c : ℂ) + t * I) n‖
      = ‖LSeries.term (fun n => (Λ n : ℂ)) (c : ℂ) n‖ := fun n => by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq, hre, Complex.ofReal_re]
  rw [h1, norm_neg, LSeries]
  exact (norm_tsum_le_tsum_norm (by simp_rw [hnorm]; exact hsum)).trans_eq (by simp_rw [hnorm])

/-- `t ↦ ζ'/ζ(c+it)` is continuous for `c > 1`. -/
theorem continuous_logDeriv_zeta_line {c : ℝ} (hc1 : 1 < c) :
    Continuous (fun t : ℝ => logDeriv riemannZeta ((c : ℂ) + t * I)) := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hs1 : ((c : ℂ) + t * I) ≠ 1 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hζ : riemannZeta ((c : ℂ) + t * I) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by simp; exact hc1)
  have han := analyticAt_riemannZeta hs1
  exact ContinuousAt.comp (f := fun t : ℝ => (c : ℂ) + t * I)
    (han.deriv.continuousAt.div han.continuousAt hζ) (by fun_prop)

/-- A continuous `φ` with `‖φ(t)‖ ≤ C/(1+t²)` times `ζ'/ζ(c+it)` is integrable. -/
theorem integrable_mul_logDeriv_zeta_of_decay {φ : ℝ → ℂ} (hφc : Continuous φ) {C : ℝ}
    (hφ : ∀ t, ‖φ t‖ ≤ C / (1 + t ^ 2)) {c : ℝ} (hc1 : 1 < c) :
    Integrable (fun t : ℝ => φ t * logDeriv riemannZeta ((c : ℂ) + t * I)) := by
  obtain ⟨_, _, hM⟩ := norm_logDeriv_zeta_le_of_one_lt_re hc1
  exact integrable_decay_mul_bdd hφc (continuous_logDeriv_zeta_line hc1) hφ hM

/-- **Integrability of `H(c+it)·ζ'/ζ(c+it)`** on `re = c ∈ (1, 3/2]`. -/
theorem integrable_Hfn_mul_logDeriv_zeta {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    Integrable (fun t : ℝ => Hfn k ((c : ℂ) + t * I) * logDeriv riemannZeta ((c : ℂ) + t * I)) := by
  obtain ⟨C, _, hC⟩ := norm_Hfn_le hk hkc
  exact integrable_mul_logDeriv_zeta_of_decay (continuous_Hfn_line hk hkc c)
    (fun t => hC c t (by linarith) (by linarith)) hc1

/-- `t ↦ Γℝ'/Γℝ(σ+it)` is continuous for `0 < σ ≤ 3/2`. -/
theorem continuous_logDeriv_Gammaℝ_line {σ : ℝ} (hσ0 : 0 < σ) (hσ2 : σ ≤ 3 / 2) :
    Continuous (fun t : ℝ => logDeriv Complex.Gammaℝ ((σ : ℂ) + t * I)) := by
  have hfun : (fun t : ℝ => logDeriv Complex.Gammaℝ ((σ : ℂ) + t * I))
      = fun t : ℝ => -((Real.log Real.pi : ℝ) : ℂ) / 2
        + (1 / 2) * Complex.digamma (((σ : ℂ) + t * I) / 2) :=
    funext fun t => logDeriv_Gammaℝ (by simp; exact hσ0)
  rw [hfun]
  refine continuous_const.add (continuous_const.mul (continuous_iff_continuousAt.mpr fun t => ?_))
  have hz : ((σ : ℂ) + t * I) / 2 ∈ Complex.integerComplement := by
    rintro ⟨n, hn⟩
    have hre := congrArg Complex.re hn; simp at hre
    have : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  exact ContinuousAt.comp (g := Complex.digamma) (f := fun t : ℝ => ((σ : ℂ) + t * I) / 2)
    (Zeta23.Stirling.differentiableAt_digamma hz).continuousAt (by fun_prop)

/-- A continuous `φ` with `‖φ(t)‖ ≤ C/(1+t²)` times `Γℝ'/Γℝ(σ+it)` (`1/2 ≤ σ ≤ 3/2`) is integrable. -/
theorem integrable_mul_logDeriv_Gammaℝ_of_decay {φ : ℝ → ℂ} (hφc : Continuous φ) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ t, ‖φ t‖ ≤ C / (1 + t ^ 2)) {σ : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 2) :
    Integrable (fun t : ℝ => φ t * logDeriv Complex.Gammaℝ ((σ : ℂ) + t * I)) := by
  obtain ⟨M, hM0, hM⟩ := norm_logDeriv_Gammaℝ_le
  exact integrable_decay_mul_log hφc (continuous_logDeriv_Gammaℝ_line (by linarith) hσ2)
    hC0 hC hM0.le (fun t => hM σ t hσ1 hσ2)

/-- **Integrability of `H(σ+it)·Γℝ'/Γℝ(σ+it)`** for `1/2 ≤ σ ≤ 3/2`. -/
theorem integrable_Hfn_mul_logDeriv_Gammaℝ {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {σ : ℝ} (hσ1 : 1 / 2 ≤ σ) (hσ2 : σ ≤ 3 / 2) :
    Integrable (fun t : ℝ => Hfn k ((σ : ℂ) + t * I) * logDeriv Complex.Gammaℝ ((σ : ℂ) + t * I)) := by
  obtain ⟨C, hC0, hC⟩ := norm_Hfn_le hk hkc
  exact integrable_mul_logDeriv_Gammaℝ_of_decay (continuous_Hfn_line hk hkc σ) hC0
    (fun t => hC σ t (by linarith) (by linarith)) hσ1 hσ2

end Majorants

/-! ## Horizontal nonvanishing & vertical folding for Λ -/

/-- Nonvanishing of Λ on the horizontal sides `im = ±R`, `1−c ≤ re ≤ c`, given `ζ ≠ 0` on
`im = ±R`, `1/2 ≤ re ≤ 2` (the left half by `Λ(1−s) = Λ(s)`). -/
theorem completedZeta_ne_zero_on_horizontals {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) {R : ℝ}
    (hζ : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 → riemannZeta s ≠ 0) :
    ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c → completedRiemannZeta s ≠ 0 := by
  have aux : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 →
      completedRiemannZeta s ≠ 0 := fun s him h1 h2 h0 => by
    rcases lt_or_ge s.re 1 with hlt | hge
    · exact hζ s him h1 h2 (((completedZeta_zeros_strip (by linarith) hlt).1).mp h0).1
    · exact Zeta23.RvM.completedRiemannZeta_ne_zero_of_one_le_re hge h0
  intro s him h1 h2
  rcases le_or_gt (1 / 2 : ℝ) s.re with hre | hre
  · exact aux s him hre (by linarith)
  · rw [← completedRiemannZeta_one_sub s]
    exact aux (1 - s) (him.elim (fun h => Or.inr (by simp [h])) (fun h => Or.inl (by simp [h])))
      (by simp; linarith) (by simp; linarith)

section Verticals

variable {k : ℝ → ℂ}

/-- The full-line integrand `F(t) := [H(c+it) + H(1−c−it)]·Λ'/Λ(c+it)`. -/
def Fline (k : ℝ → ℂ) (c : ℝ) (t : ℝ) : ℂ :=
  (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)) * logDeriv completedRiemannZeta ((c : ℂ) + t * I)

/-- On `re = c > 1`: `Λ'/Λ = Γℝ'/Γℝ + ζ'/ζ`. -/
theorem logDeriv_completedZeta_line {c : ℝ} (hc1 : 1 < c) (t : ℝ) :
    logDeriv completedRiemannZeta ((c : ℂ) + t * I)
      = logDeriv Complex.Gammaℝ ((c : ℂ) + t * I) + logDeriv riemannZeta ((c : ℂ) + t * I) :=
  logDeriv_completedZeta _
    (fun h => by have := congrArg Complex.re h; simp at this; linarith)
    (riemannZeta_ne_zero_of_one_lt_re (by simp; exact hc1)) (by simp; linarith)

/-- **Integrability of the full-line integrand.** -/
theorem integrable_Fline (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ}
    (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) : Integrable (Fline k c) := by
  obtain ⟨C, hC0, hC⟩ := norm_Hfn_le hk hkc
  set φ : ℝ → ℂ := fun t => Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)
  have hφc : Continuous φ := (continuous_Hfn_line hk hkc c).add (continuous_Hfn_reflect hk hkc c)
  have hφb : ∀ t, ‖φ t‖ ≤ (2 * C) / (1 + t ^ 2) := fun t => by
    have h1 := hC c t (by linarith) (by linarith)
    have h2 := hC (1 - c) (-t) (by linarith) (by linarith)
    rw [← one_sub_cast, neg_sq] at h2
    calc ‖φ t‖ ≤ ‖Hfn k ((c : ℂ) + t * I)‖ + ‖Hfn k (1 - c - t * I)‖ := norm_add_le _ _
      _ ≤ C / (1 + t ^ 2) + C / (1 + t ^ 2) := add_le_add h1 h2
      _ = (2 * C) / (1 + t ^ 2) := by ring
  have hΓ := integrable_mul_logDeriv_Gammaℝ_of_decay hφc (by positivity) hφb
    (by linarith : (1:ℝ) / 2 ≤ c) hc2
  have hζ := integrable_mul_logDeriv_zeta_of_decay hφc hφb hc1
  exact (hΓ.add hζ).congr (Eventually.of_forall fun t => by
    simp only [Fline, φ, logDeriv_completedZeta_line hc1 t, Pi.add_apply]; ring)

/-- Folding the left vertical side onto the right one for `H·Λ'/Λ`. -/
theorem verticals_eq (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ}
    (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) (R : ℝ) :
    VIntegral (fun s => Hfn k s * logDeriv completedRiemannZeta s) c (-R) R
      - VIntegral (fun s => Hfn k s * logDeriv completedRiemannZeta s) (1 - c) (-R) R
      = I • ∫ t in (-R)..R, Fline k c t := by
  have hLc : Continuous (fun t : ℝ => logDeriv completedRiemannZeta ((c : ℂ) + t * I)) := by
    rw [show (fun t : ℝ => logDeriv completedRiemannZeta ((c:ℂ) + t * I)) =
        fun t : ℝ => logDeriv Complex.Gammaℝ ((c : ℂ) + t * I)
          + logDeriv riemannZeta ((c : ℂ) + t * I) from funext (logDeriv_completedZeta_line hc1)]
    exact (continuous_logDeriv_Gammaℝ_line (by linarith) hc2).add (continuous_logDeriv_zeta_line hc1)
  have h := verticals_fold_of hk hkc hLc hLc (fun y => by
    have hs : ((1 - c : ℝ) : ℂ) + y * I = 1 - ((c : ℂ) + ((-y : ℝ) : ℂ) * I) := by push_cast; ring
    have h0 : (c : ℂ) + ((-y:ℝ):ℂ) * I ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    have h1 : (c : ℂ) + ((-y:ℝ):ℂ) * I ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith
    rw [hs, logDeriv_completedZeta_one_sub _ h0 h1]) R
  rw [h]; congr 1
  exact intervalIntegral.integral_congr fun t _ => by simp only [Fline]; ring

/-- The truncated integrals converge to the full-line integral along any `R_j ≥ j`. -/
theorem tendsto_interval_Fline (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ}
    (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) {R : ℕ → ℝ} (hR : ∀ j : ℕ, (j : ℝ) ≤ R j) :
    Tendsto (fun j : ℕ => ∫ t in (-R j)..R j, Fline k c t) atTop (𝓝 (∫ t, Fline k c t)) :=
  tendsto_intervalIntegral_of_integrable (integrable_Fline hk hkc hc1 hc2) hR

end Verticals

end WeilEF
end Zeta23
