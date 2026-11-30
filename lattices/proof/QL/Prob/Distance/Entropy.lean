/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Mixtures
import QL.Prob.Distance.Pinsker
import QL.Prob.Pmf.Mean
public import PaperDetails.Common.Probability
import QL.Prob.Distance.Mixture
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-! # Kullback-Leibler divergence of discrete distributions: the chain rule and Pinsker's inequality -/

public section

open MeasureTheory InformationTheory Real
open scoped ENNReal

namespace PMF

variable {α β : Type*} {B : α → Type*} {μ ν : PMF α} {D : ℝ≥0∞}

/-- The Kullback-Leibler divergence of `ν` with respect to `μ`. -/
@[expose] noncomputable def kl (ν μ : PMF α) : ℝ≥0∞ := letI : MeasurableSpace α := ⊤; klDiv ν.toMeasure μ.toMeasure

/-- The law of the pair of a draw `a` from `μ` and a draw from `K a`. -/
noncomputable def sigma (μ : PMF α) (K : ∀ a, PMF (B a)) : PMF (Σ a, B a) :=
  ⟨fun p => μ p.1 * K p.1 p.2,
    ENNReal.summable.hasSum_iff.2 (by simp [ENNReal.tsum_sigma', ENNReal.tsum_mul_left, (K _).tsum_coe])⟩

private theorem sigma_apply (K : ∀ a, PMF (B a)) (a : α) (b : B a) : μ.sigma K ⟨a, b⟩ = μ a * K a b := rfl

theorem map_sigma (K : ∀ a, PMF (B a)) (f : (Σ a, B a) → β) :
    (μ.sigma K).map f = μ.bind fun a => (K a).map fun b => f ⟨a, b⟩ := by
  ext c
  simp [ENNReal.tsum_sigma', sigma_apply, ← ENNReal.tsum_mul_left]

@[simp] theorem kl_self (μ : PMF α) : μ.kl μ = 0 := @klDiv_self _ ⊤ _ _

theorem kl_map_le (f : α → β) : (ν.map f).kl (μ.map f) ≤ ν.kl μ := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  simpa only [kl, ← toMeasure_map f _ measurable_from_top] using klDiv_map_le _ _ measurable_from_top

private theorem support_subset (h : ν.kl μ ≠ ⊤) : ν.support ⊆ μ.support := fun a ha zero => by
  let : MeasurableSpace α := ⊤
  have := (klDiv_ne_top_iff.1 h).1 ((μ.toMeasure_apply_singleton a trivial).trans zero)
  exact ha ((ν.toMeasure_apply_singleton a trivial).symm.trans this)

private theorem mul_ratio (ac : ν.support ⊆ μ.support) (a : α) : μ a * .ofReal (ν.real a / μ.real a) = ν a := by
  by_cases ha : a ∈ μ.support
  · rw [ENNReal.ofReal_div_of_pos (real_pos ha), ofReal_real, ofReal_real,
      ENNReal.mul_div_cancel ha (μ.apply_ne_top a)]
  · rw [(μ.apply_eq_zero_iff a).2 ha, (ν.apply_eq_zero_iff a).2 fun h => ha (ac h), zero_mul]

private theorem kl_eq_tsum (ac : ν.support ⊆ μ.support) :
    ν.kl μ = ∑' a, μ a * .ofReal (klFun (ν.real a / μ.real a)) := by
  let : MeasurableSpace α := ⊤
  have density : ν.toMeasure = μ.toMeasure.withDensity fun a => .ofReal (ν.real a / μ.real a) := by
    ext s hs
    rw [withDensity_apply _ hs, ← lintegral_indicator hs, lintegral_toMeasure, toMeasure_apply _ hs]
    exact tsum_congr fun a => by by_cases ha : a ∈ s <;> simp [ha, mul_ratio ac]
  rw [kl, klDiv_eq_lintegral_klFun_of_ac (density ▸ withDensity_absolutelyContinuous ..), ← lintegral_toMeasure,
    density]
  refine lintegral_congr_ae ?_
  filter_upwards [μ.toMeasure.rnDeriv_withDensity (f := fun a => .ofReal (ν.real a / μ.real a)) measurable_from_top]
    with a ha
  rw [ha, ENNReal.toReal_ofReal (div_nonneg (ν.real_nonneg a) (μ.real_nonneg a))]

theorem kl_eq_sum [Fintype α] (h : ∀ a, 0 < μ.real a) :
    ν.kl μ = .ofReal (∑ a, ν.real a * log (ν.real a / μ.real a)) := by
  have term (a) : μ.real a * klFun (ν.real a / μ.real a) =
      ν.real a * log (ν.real a / μ.real a) + (μ.real a - ν.real a) := by
    rw [klFun_apply]
    field [(h a).ne']
  rw [kl_eq_tsum fun a _ => mem_support_iff_real.2 (h a).ne',
    tsum_mul_ofReal (fun a => klFun_nonneg (by positivity)) (hasSum_fintype _)]
  simp [term, Finset.sum_add_distrib, sum_real]

private theorem klFun_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ENNReal.ofReal (klFun (x * y)) + (.ofReal x + .ofReal y) =
      .ofReal (klFun x) * .ofReal y + .ofReal x * .ofReal (klFun y) + (.ofReal x * .ofReal y + 1) := by
  have := klFun_nonneg hx
  have := klFun_nonneg hy
  have := klFun_nonneg (mul_nonneg hx hy)
  rw [← ENNReal.ofReal_one]
  simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  have product := negMulLog_mul x y
  simp only [klFun_apply, negMulLog] at product ⊢
  exact congrArg _ (by linarith)

/-- The chain rule as an inequality, where `D` bounds the relative entropies of the second draws. -/
theorem kl_sigma_le {K K' : ∀ a, PMF (B a)} (h : ∀ a ∈ ν.support, (K a).kl (K' a) ≤ D) :
    (ν.sigma K).kl (μ.sigma K') ≤ ν.kl μ + D := by
  obtain top | finite := eq_or_ne (ν.kl μ + D) ⊤
  · simp [top]
  have first := support_subset (ENNReal.add_ne_top.1 finite).1
  have second (a) (ha) := support_subset (ne_top_of_le_ne_top (ENNReal.add_ne_top.1 finite).2 (h a ha))
  have both : (ν.sigma K).support ⊆ (μ.sigma K').support := fun ⟨a, b⟩ mem =>
    have ⟨ha, hb⟩ := mul_ne_zero_iff.1 mem
    mul_ne_zero (first ha) (second a ha hb)
  rw [kl_eq_tsum both, kl_eq_tsum first, ENNReal.tsum_sigma', ← ν.tsum_mul_const D, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  simp only [real, sigma_apply, ENNReal.toReal_mul, mul_div_mul_comm, mul_assoc, ENNReal.tsum_mul_left]
  by_cases ha : ν a = 0
  · simp [ha, ENNReal.tsum_mul_right]
  have summed := congrArg (∑' b, K' a b * · b) (funext fun b => klFun_mul (x := ν.real a / μ.real a)
    (y := (K a).real b / (K' a).real b) (by positivity) (by positivity))
  simp only [mul_add, ENNReal.tsum_add, mul_left_comm (K' a _), ENNReal.tsum_mul_left, mul_ratio (second a ha),
    tsum_mul_const, tsum_coe, mul_one, ← kl_eq_tsum (second a ha)] at summed
  refine (congrArg _ ((ENNReal.add_left_inj (by finiteness)).1 summed)).trans_le ?_
  grw [mul_add, ← mul_assoc, mul_ratio first, h a ha, real, real]

/-- Pinsker's inequality. -/
theorem tv_le_sqrt_kl {D : ℝ} (hD : 0 ≤ D) (h : ν.kl μ ≤ .ofReal D) : ν.totalVariation μ ≤ √(D / 2) := by
  let : MeasurableSpace α := ⊤
  exact ν.tv_toMeasure μ ▸ Measure.tv_le_sqrt_of_klDiv_le _ _ hD h

end PMF
