/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.TwoSteps
import Mathlib.Analysis.Complex.ExponentialBounds
import QL.Prob.Pmf.Indep

/-! # Tail bounds from exponential moments; the Chernoff bound -/

public section

open MeasureTheory Real

/-- Markov's inequality for `exp f`. -/
theorem MeasureTheory.Measure.real_le_mul_exp_neg {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : AEMeasurable f μ) {B : ℝ} (hB : 0 ≤ B) (h : ∫⁻ a, .ofReal (exp (f a)) ∂μ ≤ .ofReal B) (t : ℝ) :
    μ.real {a | t ≤ f a} ≤ B * exp (-t) := by
  have markov := mul_meas_ge_le_lintegral₀ (measurable_exp.comp_aemeasurable hf).ennreal_ofReal (.ofReal (exp t))
  have := ENNReal.toReal_le_of_le_ofReal hB (markov.trans h)
  simp only [ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, Function.comp, exp_le_exp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (exp_pos _).le] at this
  rwa [exp_neg, ← div_eq_mul_inv, le_div_iff₀' (exp_pos _)]

namespace PMF

variable {α ι : Type*} [Fintype ι] (μ : ι → PMF α) {f : ι → α → ℝ}

/-- Markov's inequality for `exp f`. -/
theorem pr_le_mul_exp_neg {μ : PMF α} {f : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∑' a, μ a * .ofReal (exp (f a)) ≤ .ofReal B)
    (t : ℝ) : μ.prob {a | t ≤ f a} ≤ B * exp (-t) := by
  let : MeasurableSpace α := ⊤
  exact μ.real_toMeasure trivial ▸
    Measure.real_le_mul_exp_neg measurable_from_top.aemeasurable hB (μ.lintegral_toMeasure _ ▸ h) t

/-- Markov's inequality for the exponential of a sum of independent terms. -/
theorem pr_pi_le_sum_of_exp {c : ι → ℝ} (h : ∀ i, ∑' a, μ i a * .ofReal (exp (f i a)) ≤ .ofReal (exp (c i))) (t : ℝ) :
    (pi μ).prob {x | t ≤ ∑ i, f i (x i)} ≤ exp (∑ i, c i - t) := by
  rw [sub_eq_add_neg, exp_add]
  refine pr_le_mul_exp_neg (exp_pos _).le ?_ t
  simp only [exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  rw [tsum_pi_mul_prod μ fun i a => .ofReal (exp (f i a))]
  exact Finset.prod_le_prod fun i _ => h i

theorem pr_pi_le_sum_of_ex_exp {c : ι → ℝ} (h : ∀ i, ((μ i).expectation fun a => exp (f i a)) ≤ exp (c i)) (t : ℝ)
    (hf : ∀ i, (μ i).HasEx fun a => exp (f i a) := by intros; bdd) :
    (pi μ).prob {x | t ≤ ∑ i, f i (x i)} ≤ exp (∑ i, c i - t) :=
  pr_pi_le_sum_of_exp μ (fun i => ((hf i).tsum_mul_ofReal fun _ => (exp_pos _).le).trans_le
    (ENNReal.ofReal_le_ofReal (h i))) t

/-- The exponential moment of a number in `[0, 1]` is at most that of a Poisson variable with the same mean. -/
theorem ex_exp_mul_le (μ : PMF α) {f : α → ℝ} (h : ∀ a, f a ∈ Set.Icc (0 : ℝ) 1) (θ : ℝ) :
    (μ.expectation fun a => exp (θ * f a)) ≤ exp ((exp θ - 1) * μ.expectation f) := by
  have convex (a) : exp (θ * f a) ≤ (exp θ - 1) * f a + 1 := by
    have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ θ) (sub_nonneg.2 (h a).2) (h a).1 (by ring)
    simp only [smul_eq_mul, exp_zero, mul_zero, zero_add, mul_comm (f a) θ] at this
    linarith
  exact (ex_le_affine fun a _ => convex a).trans (add_one_le_exp _)

/-- The Chernoff bound for a sum of independent numbers in `[0, 1]`, lower tail. -/
theorem pr_pi_sum_le_half (h : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) {g : ℝ} (hg : 0 ≤ g)
    (le : g ≤ ∑ i, (μ i).expectation (f i)) :
    (pi μ).prob {x | ∑ i, f i (x i) ≤ g / 2} ≤ exp (-(g / 8)) := by
  have H := pr_pi_le_sum_of_ex_exp μ (fun i => ex_exp_mul_le (μ i) (h i) (-log 2)) (-log 2 * (g / 2))
  simp only [← Finset.mul_sum, exp_neg, exp_log two_pos] at H
  refine (pr_mono _ fun x hx => ?_).trans (H.trans (exp_le_exp.2 (by nlinarith [log_two_lt_d9])))
  exact mul_le_mul_of_nonpos_left hx (neg_nonpos.2 (log_nonneg one_le_two))

end PMF
