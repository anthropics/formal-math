/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Analytic/Stirling.lean — shared Stirling/digamma asymptotics.

This is the shared home for complex Stirling-type asymptotics of Γ, log Γ and ψ = Γ'/Γ.
Consumers:
  • Zeta23/GammaFacts/Mu.lean: ψ on the vertical line Re = 1/4, error O(1/τ²);
    the trigamma series for the μ′ bound;
  • the Riemann–von Mangoldt argument: Im log Γ(1/4 + iT/2) main term; |Γ| growth
    in strips;
  • the explicit-formula argument: digamma growth on vertical strips.
Builds on Zeta23.GammaFacts.Series: digamma_series, hasSum_digamma_series,
summable_digamma_series, inv_gamma_eq_prod (Weierstrass product for 1/Γ).
-/
import Zeta23.GammaFacts.Series

noncomputable section

namespace Zeta23
namespace Stirling

open Complex Filter Topology

/-- ψ is differentiable on the integer complement (Γ is analytic and nonvanishing there). -/
theorem differentiableAt_digamma {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    DifferentiableAt ℂ Complex.digamma z := by
  have hΓan : AnalyticAt ℂ Complex.Gamma z := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [isOpen_compl_range_intCast.mem_nhds hz] with w hw
    exact Complex.differentiableAt_Gamma w fun m h => hw ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero fun m h => hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  exact ((hΓan.deriv.div hΓan hΓne).congr (by filter_upwards with w; rw [Complex.digamma_def, logDeriv_apply]; rfl)).differentiableAt

private lemma norm_nat_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

private lemma summable_digamma_majorant (z : ℂ) {ε : ℝ} (hε0 : 0 < ε) :
    Summable (fun n : ℕ => (‖z‖ + ε / 2) / (((n : ℝ) + 1) * (‖z + ((n : ℂ) + 1)‖ - ε / 2))) := by
  refine Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => 2 * (‖z‖ + ε / 2) * ((((n : ℝ) + 1) ^ 2)⁻¹)) ?_ ?_
  · have h2 : Summable (fun n : ℕ => (((n : ℝ)) ^ 2)⁻¹) := by
      simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using
        Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)
    refine Summable.mul_left _ ?_; simpa [add_comm] using (summable_nat_add_iff 1).mpr h2
  · rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop ⌈2 * (‖z‖ + ε / 2 + 1)⌉₊] with n hn
    have hn2 : 2 * (‖z‖ + ε / 2 + 1) ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    have hzn : ((n : ℝ) + 1) / 2 ≤ ‖z + ((n : ℂ) + 1)‖ - ε / 2 := by
      have h1 := norm_sub_le (z + ((n : ℂ) + 1)) z
      rw [show (z + ((n : ℂ) + 1)) - z = ((n : ℂ) + 1) by ring, norm_nat_add_one n] at h1
      linarith [norm_nonneg z]
    have hdpos : (0 : ℝ) < ‖z + ((n : ℂ) + 1)‖ - ε / 2 := by linarith [show (0 : ℝ) < ((n : ℝ) + 1) / 2 by positivity]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (‖z‖ + ε / 2) / (((n : ℝ) + 1) * (‖z + ((n : ℂ) + 1)‖ - ε / 2))
        ≤ (‖z‖ + ε / 2) / (((n : ℝ) + 1) * (((n : ℝ) + 1) / 2)) := by gcongr
      _ = 2 * (‖z‖ + ε / 2) * ((((n : ℝ) + 1) ^ 2)⁻¹) := by field_simp

/-- Trigamma termwise series (used in Zeta23/GammaFacts/Mu.lean, deriv_bound).
ψ′(z) = Σ_{n≥0} 1/(z+n)², differentiating the digamma series termwise.   -/
theorem hasSum_trigamma {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / (z + n) ^ 2) (deriv Complex.digamma z) := by
  obtain ⟨ε, hε0, hball⟩ := Metric.isOpen_iff.mp isOpen_compl_range_intCast z hz
  set U : Set ℂ := Metric.ball z (ε / 2)
  have hzU : z ∈ U := Metric.mem_ball_self (by positivity)
  have hUsub : U ⊆ Complex.integerComplement := (Metric.ball_subset_ball (by linarith)).trans hball
  have hδ : ∀ n : ℕ, ε / 2 < ‖z + ((n : ℂ) + 1)‖ := fun n => by
    by_contra hle; push Not at hle
    exact hball (by rw [Metric.mem_ball, dist_eq_norm, show -((n : ℂ) + 1) - z = -(z + ((n : ℂ) + 1)) by ring, norm_neg]; linarith)
      ⟨-((n : ℤ) + 1), by push_cast; ring⟩
  set F : ℕ → ℂ → ℂ := fun n w => 1 / ((n : ℂ) + 1) - 1 / (w + n + 1)
  have hterm_ne : ∀ (n : ℕ) (w : ℂ), w ∈ U → w + ((n : ℂ) + 1) ≠ 0 := fun n w hw h0 => by
    have hwz : ‖w - z‖ < ε / 2 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hw
    have : ‖z + ((n : ℂ) + 1)‖ = ‖w - z‖ := by
      rw [show z + ((n : ℂ) + 1) = (z - w) + (w + ((n : ℂ) + 1)) by ring, h0, add_zero, norm_sub_rev]
    linarith [hδ n]
  have hFle : ∀ (n : ℕ) (w : ℂ), w ∈ U →
      ‖F n w‖ ≤ (‖z‖ + ε / 2) / (((n : ℝ) + 1) * (‖z + ((n : ℂ) + 1)‖ - ε / 2)) := fun n w hw => by
    have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    have hw0 := hterm_ne n w hw
    have hw0' : w + (n : ℂ) + 1 ≠ 0 := by rw [add_assoc]; exact hw0
    have hident : F n w = w / (((n : ℂ) + 1) * (w + ((n : ℂ) + 1))) := by
      dsimp only [F]; rw [show w + ((n : ℂ) + 1) = w + (n : ℂ) + 1 by ring]; field_simp; ring
    have hwz : ‖w - z‖ < ε / 2 := by rw [← dist_eq_norm]; exact Metric.mem_ball.mp hw
    have hwb : ‖w‖ ≤ ‖z‖ + ε / 2 := by
      have h1 := norm_add_le z (w - z); rw [add_sub_cancel] at h1; linarith
    have hdl : ‖z + ((n : ℂ) + 1)‖ - ε / 2 ≤ ‖w + ((n : ℂ) + 1)‖ := by
      have h1 : ‖z + ((n : ℂ) + 1)‖ ≤ ‖w + ((n : ℂ) + 1)‖ + ‖z - w‖ := by
        rw [show z + ((n : ℂ) + 1) = (w + ((n : ℂ) + 1)) + (z - w) by ring]; exact norm_add_le _ _
      rw [norm_sub_rev] at h1; linarith
    have hdpos : (0 : ℝ) < ‖z + ((n : ℂ) + 1)‖ - ε / 2 := by linarith [hδ n]
    rw [hident, norm_div, norm_mul, norm_nat_add_one n]; gcongr
  have hFdiff : ∀ n : ℕ, DifferentiableOn ℂ (F n) U := fun n w hw =>
    (DifferentiableAt.sub (differentiableAt_const _)
      ((differentiableAt_const (1 : ℂ)).div ((differentiableAt_id.add_const (n : ℂ)).add_const 1)
        (by rw [add_assoc]; exact hterm_ne n w hw))).differentiableWithinAt
  have hkey := hasSum_deriv_of_summable_norm (summable_digamma_majorant z hε0) hFdiff Metric.isOpen_ball hFle hzU
  have hderiv_term : ∀ n : ℕ, deriv (F n) z = 1 / (z + ((n : ℂ) + 1)) ^ 2 := fun n => by
    have h5 := (((hasDerivAt_id' z).add_const ((n : ℂ) + 1)).fun_inv (hterm_ne n z hzU)).const_sub (1 / ((n : ℂ) + 1))
    rw [show F n = fun w => 1 / ((n : ℂ) + 1) - (w + ((n : ℂ) + 1))⁻¹ from
      funext fun w => by simp [F, one_div, add_assoc], h5.deriv]; ring
  have hsum_eq : (fun w : ℂ => ∑' n : ℕ, F n w)
      =ᶠ[nhds z] fun w => Complex.digamma w + (Real.eulerMascheroniConstant : ℂ) + 1 / w := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hzU] with w hw
    exact (Zeta23.DigammaSeries.hasSum_digamma_series (hUsub hw)).tsum_eq
  have hRHSd : HasDerivAt (fun w => Complex.digamma w + (Real.eulerMascheroniConstant : ℂ) + 1 / w)
      (deriv Complex.digamma z + (-1 / z ^ 2)) z :=
    ((differentiableAt_digamma hz).hasDerivAt.add_const ((Real.eulerMascheroniConstant : ℝ) : ℂ)).add
      (show HasDerivAt (fun w : ℂ => 1 / w) (-1 / z ^ 2) z by
        simpa only [one_div, neg_div] using (hasDerivAt_id' z).fun_inv (Complex.integerComplement.ne_zero hz))
  rw [hsum_eq.deriv_eq, hRHSd.deriv, funext hderiv_term,
    show (fun n : ℕ => 1 / (z + ((n : ℂ) + 1)) ^ 2) = fun n : ℕ => (fun m : ℕ => 1 / (z + (m : ℂ)) ^ 2) (n + 1) from
      funext fun n => by push_cast; ring_nf] at hkey
  have hfin := (hasSum_nat_add_iff (f := fun m : ℕ => 1 / (z + (m : ℂ)) ^ 2) 1).mp hkey
  rwa [show deriv Complex.digamma z + -1 / z ^ 2 + ∑ i ∈ Finset.range 1, (1 : ℂ) / (z + (i : ℂ)) ^ 2 =
    deriv Complex.digamma z by rw [Finset.sum_range_one]; simp only [Nat.cast_zero, add_zero]; ring] at hfin

/- `digamma_growth_strip` (coarse digamma growth on the EF strip) is proved as
   Zeta23.WeilEF.digamma_growth_strip in Zeta23/WeilEF/VerticalLine.lean, which is what
   the consumers (Horizontal.lean, FullLine.lean) use. -/

end Stirling
end Zeta23
