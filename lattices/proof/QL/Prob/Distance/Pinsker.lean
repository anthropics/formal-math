/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Distance.Measure
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import QLStatement.Base.Math.Mixture
import QL.Prob.Measure.Subgaussian
public import QL.Tactic.Small
import QL.Prob.Measure.Bounded
public import PaperDetails.Common.Mixtures

/-! # The Kullback–Leibler divergence: Pinsker's inequality, measures with a known density -/

open InformationTheory ProbabilityTheory Real
open scoped ENNReal

/-- Young's inequality for the exponential function. -/
private theorem mul_le_klFun_add_exp {x : ℝ} (hx : 0 ≤ x) (y : ℝ) : x * y ≤ klFun x + (exp y - 1) := by
  obtain rfl | hx := hx.eq_or_lt
  · simp [klFun_zero, exp_nonneg]
  have tangent := mul_le_mul_of_nonneg_left (add_one_le_exp (y - log x)) hx.le
  rw [exp_sub, exp_log hx, mul_div_cancel₀ _ hx.ne'] at tangent
  linarith [klFun_apply x]

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Gibbs' inequality, for bounded functions. -/
private theorem integral_le_klDiv_add (h : klDiv μ ν ≠ ∞) {g : α → ℝ} (hg : Integrable g μ)
    (hg' : Integrable (fun x => exp (g x)) ν) : ∫ x, g x ∂μ ≤ (klDiv μ ν).toReal + (∫ x, exp (g x) ∂ν - 1) := by
  obtain ⟨ac, hi⟩ := klDiv_ne_top_iff.1 h
  have hk := (integrable_klFun_rnDeriv_iff ac).2 hi
  have rest : Integrable (fun x => exp (g x) - 1) ν := hg'.sub (integrable_const 1)
  calc ∫ x, g x ∂μ = ∫ x, (μ.rnDeriv ν x).toReal * g x ∂ν := (integral_rnDeriv_smul ac).symm
    _ ≤ ∫ x, klFun (μ.rnDeriv ν x).toReal + (exp (g x) - 1) ∂ν := integral_mono ((integrable_rnDeriv_smul_iff ac).2 hg)
        (hk.add rest) fun x => mul_le_klFun_add_exp ENNReal.toReal_nonneg _
    _ = _ := by
        rw [integral_add hk rest, integral_sub hg' (integrable_const 1), toReal_klDiv_eq_integral_klFun ac]
        simp

/-- Gibbs' inequality for a multiple of the indicator function of `B`, and Hoeffding's lemma. -/
private theorem two_mul_sq_le (h : klDiv μ ν ≠ ∞) {B : Set α} (hB : MeasurableSet B) :
    2 * (μ.real B - ν.real B) ^ 2 ≤ (klDiv μ ν).toReal := by
  set l := 4 * (μ.real B - ν.real B)
  obtain ⟨int, small⟩ := QL.integral_exp_centered_le_one (μ := ν) (measurable_one.indicator hB).aemeasurable
    (.of_forall B.indicator_one_mem_Icc) l
  simp only [integral_indicator_one hB, sub_zero, one_pow, mul_one] at int small
  have one : Integrable (B.indicator (1 : α → ℝ)) μ := (integrable_const 1).indicator hB
  have centered := (one.sub (integrable_const (ν.real B))).const_mul l
  have gibbs := integral_le_klDiv_add μ ν h (g := fun x => l * (B.indicator 1 x - ν.real B) - l ^ 2 / 8)
    (centered.sub (integrable_const _)) int
  rw [integral_sub (by exact centered) (integrable_const _), integral_const_mul, integral_sub one (integrable_const _),
    integral_indicator_one hB] at gibbs
  simp only [integral_const, probReal_univ, one_smul, l] at gibbs small
  linarith

/-- Pinsker's inequality. -/
public theorem tv_le_sqrt_klDiv (h : klDiv μ ν ≠ ∞) : μ.totalVariation ν ≤ √((klDiv μ ν).toReal / 2) := by
  refine tv_le_of_real_le μ ν fun B hB => ?_
  rw [← sub_le_iff_le_add']
  exact Real.le_sqrt_of_sq_le (by linarith [two_mul_sq_le μ ν h hB])

/-- The same from a bound for the divergence. -/
public theorem tv_le_sqrt_of_klDiv_le {D : ℝ} (hD : 0 ≤ D) (h : klDiv μ ν ≤ .ofReal D) :
    μ.totalVariation ν ≤ √(D / 2) := by
  refine (tv_le_sqrt_klDiv _ _ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h)).trans ?_
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal hD h

end MeasureTheory.Measure

namespace QL

open MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- The Kullback–Leibler divergence of a measure with the density `e^g`. -/
public theorem klDiv_of_exp_density {g : X → ℝ} (hg : Measurable g) (e : μ = ν.withDensity fun x => .ofReal (exp (g x)))
    (hi : Integrable g μ) : klDiv μ ν = .ofReal (∫ x, g x ∂μ) := by
  have ac : μ ≪ ν := e ▸ withDensity_absolutelyContinuous _ _
  have hl : llr μ ν =ᵐ[μ] g := by
    filter_upwards [ac.ae_le (Measure.rnDeriv_withDensity ν hg.exp.ennreal_ofReal)] with x hx
    rw [llr, e, hx, ENNReal.toReal_ofReal (exp_pos _).le, log_exp]
  rw [klDiv_of_ac_of_integrable ac (hi.congr hl.symm), integral_congr_ae hl]
  simp

/-- Pinsker's inequality with a known divergence. -/
public theorem tv_le_of_klDiv {k t : ℝ} (e : klDiv μ ν = .ofReal k) (ht : 0 ≤ t) (le : k ≤ 2 * t ^ 2) :
    μ.totalVariation ν ≤ t := by
  simpa [sqrt_sq ht] using μ.tv_le_sqrt_of_klDiv_le ν (by positivity) (e.trans_le (ENNReal.ofReal_le_ofReal le))

end QL
