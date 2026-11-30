/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Covariance
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import QL.Prob.Measure.Bounded
import QL.Prob.Pmf.Tv

/-! # The distance along a differentiable family of laws, from the covariances of events with the score -/

public section

open Real

variable {α : Type*} {C : ℝ}

namespace PMF

/-- The mean value theorem for the probabilities of finite events. -/
theorem tv_le_of_hasDerivAt {μ : ℝ → PMF α} {a b : ℝ} (slope : ∀ s : Finset α, ∀ t ∈ Set.uIcc a b,
    ∃ d, HasDerivAt (fun t => (μ t).prob s) d t ∧ |d| ≤ C) : (μ a).totalVariation (μ b) ≤ C * |a - b| := by
  refine tv_le_of_finset fun s => ?_
  choose! d deriv bound using slope s
  exact sub_le_iff_le_add'.1 (le_of_abs_le ((convex_uIcc ..).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (deriv t ht).hasDerivWithinAt) bound Set.right_mem_uIcc Set.left_mem_uIcc))

/-- If the derivative of the logarithm of each probability is the score `f` minus its mean, then the derivative of the
probability of an event is its covariance with the score. -/
theorem tv_le_of_score {μ : ℝ → PMF α} {f : ℝ → α → ℝ} (pos : ∀ t x, 0 < (μ t).real x)
    (score : ∀ t x, HasDerivAt (fun t => log ((μ t).real x)) (f t x - (μ t).expectation (f t)) t)
    (small : ∀ t (A : Set α), |(μ t).cov (A.indicator 1) (f t)| ≤ C) (a b : ℝ) :
    (μ a).totalVariation (μ b) ≤ C * |a - b| := by
  classical
  refine tv_le_of_hasDerivAt fun s t _ => ⟨∑ x ∈ s, (μ t).real x * (f t x - (μ t).expectation (f t)), ?_, ?_⟩
  · simp only [pr_finset]
    exact .fun_sum fun x _ => by simpa only [exp_log (pos _ x)] using (score t x).exp
  · refine le_of_eq_of_le (congrArg _ ?_) (small t s)
    rw [cov, ex_indicator_one, pr_finset, Finset.sum_mul, expectation.eq_1 _ fun x => _ * f t x,
      tsum_eq_sum (s := s) fun x hx => by simp [hx], ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x hx => by simp [hx, mul_sub]

/-- The distance is at most half the root of the second moment of the score. -/
theorem tv_le_of_hasDerivAt_log {μ : ℝ → PMF α} {f : ℝ → α → ℝ} (hC : 0 ≤ C) (pos : ∀ t x, 0 < (μ t).real x)
    (score : ∀ t x, HasDerivAt (fun t => log ((μ t).real x)) (f t x - (μ t).expectation (f t)) t)
    (second : ∀ t, ((μ t).HasEx fun x => f t x ^ 2) ∧ ((μ t).expectation fun x => f t x ^ 2) ≤ C ^ 2) :
    (μ 0).totalVariation (μ 1) ≤ C / 2 := by
  simpa using tv_le_of_score pos score (fun t A => abs_cov_le_half (m := 0) A.indicator_one_mem_Icc hC
    (by simpa using (second t).1) (by simpa using (second t).2)) 0 1

/-- The mean value theorem: if the probability of every event has a derivative in `ln σ` of absolute value at most `C`,
then the distributions at two widths are within statistical distance `C |ln (σ'/σ)|`. -/
theorem tv_le_of_hasDerivAt_scale {μ : ℝ → PMF α} {σ σ' : ℝ} (hσ : 0 < σ) (hσ' : 0 < σ')
    (slope : ∀ A : Set α, ∀ l ∈ Set.uIcc 0 (log (σ' / σ)),
      ∃ d, HasDerivAt (fun l => (μ (σ * exp l)).expectation (A.indicator 1)) d l ∧ |d| ≤ C) :
    (μ σ).totalVariation (μ σ') ≤ C * |log (σ' / σ)| := by
  simp only [ex_indicator_one] at slope
  simpa [exp_log (div_pos hσ' hσ), mul_div_cancel₀ _ hσ.ne'] using
    tv_le_of_hasDerivAt (μ := fun l => μ (σ * exp l)) fun s => slope s

end PMF
