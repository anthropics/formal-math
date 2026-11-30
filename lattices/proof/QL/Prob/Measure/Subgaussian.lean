/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Moments.SubGaussian
import QL.Analysis.Measure.Inequalities
import QL.Analysis.Measure.Integrable

/-! # Subgaussian variables: Hoeffding's lemma, a strict tail bound, the mean of a maximum -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Hoeffding's lemma, for the exponential divided by the bound for its mean. -/
theorem integral_exp_centered_le_one [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) {a b : ℝ}
    (mem : ∀ᵐ ω ∂μ, X ω ∈ Set.Icc a b) (t : ℝ) :
    Integrable (fun ω => exp (t * (X ω - ∫ ω, X ω ∂μ) - t ^ 2 * (b - a) ^ 2 / 8)) μ ∧
      ∫ ω, exp (t * (X ω - ∫ ω, X ω ∂μ) - t ^ 2 * (b - a) ^ 2 / 8) ∂μ ≤ 1 := by
  have hoeffding := hasSubgaussianMGF_of_mem_Icc hX mem
  simp only [exp_sub]
  refine ⟨(hoeffding.integrable_exp_mul t).div_const _, ?_⟩
  rw [integral_div, div_le_one (exp_pos _)]
  refine (hoeffding.mgf_le t).trans_eq (congrArg _ ?_)
  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, div_pow, sq_abs, NNReal.coe_ofNat]
  ring

/-- Markov's inequality for `exp (t X)` is strict, because `X < t` has positive probability. -/
theorem measure_ge_lt_of_subgaussian [IsProbabilityMeasure μ] {X : Ω → ℝ} (meas : Measurable X)
    (h : HasSubgaussianMGF X 1 μ) {t : ℝ} (ht : 0 < t) : μ.real {ω | t ≤ X ω} < exp (-t ^ 2 / 2) := by
  have hA : MeasurableSet {ω | t ≤ X ω} := measurableSet_le measurable_const meas
  have int := h.integrable_exp_mul t
  have lt_one : μ.real {ω | t ≤ X ω} < 1 :=
    (h.measure_ge_le ht.le).trans_lt (exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by simpa using by positivity) (by simp)))
  have rest_pos : 0 < ∫ ω in {ω | t ≤ X ω}ᶜ, exp (t * X ω) ∂μ := by
    have : NeZero (μ.restrict {ω | t ≤ X ω}ᶜ) := ⟨fun zero => lt_one.ne <| by
      rw [Measure.restrict_eq_zero, prob_compl_eq_zero_iff hA] at zero
      simp [Measure.real, zero]⟩
    exact integral_exp_pos int.integrableOn
  refine lt_of_mul_lt_mul_right ?_ (exp_pos (t * t)).le
  calc μ.real {ω | t ≤ X ω} * exp (t * t) = ∫ _ in {ω | t ≤ X ω}, exp (t * t) ∂μ := by simp
    _ ≤ ∫ ω in {ω | t ≤ X ω}, exp (t * X ω) ∂μ :=
        setIntegral_mono_on integrableOn_const int.integrableOn hA fun ω hω => by gcongr; exact hω
    _ < mgf X μ t := by rw [mgf, ← integral_add_compl hA int]; linarith
    _ ≤ exp (1 * t ^ 2 / 2) := h.mgf_le t
    _ = exp (-t ^ 2 / 2) * exp (t * t) := by rw [← exp_add]; ring_nf

/-- The maximum of `m` subgaussian variables. -/
theorem integral_iSup_le_of_subgaussian [IsProbabilityMeasure μ] {ι : Type} [Fintype ι] [Nonempty ι] {X : ι → Ω → ℝ}
    {s : ℝ≥0} (h : ∀ i, HasSubgaussianMGF (X i) (s ^ 2) μ) :
    ∫ x, ⨆ i, X i x ∂μ ≤ s * √(2 * log (Fintype.card ι)) := by
  have hi := integrable_iSup fun i => (h i).integrable
  have hm : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have jensen (t : ℝ) (ht : 0 < t) : t * ∫ x, ⨆ i, X i x ∂μ ≤ log (Fintype.card ι) + s ^ 2 * t ^ 2 / 2 := by
    have sum := integrable_finsetSum Finset.univ fun i _ => (h i).integrable_exp_mul t
    have le (x : Ω) : exp (t * ⨆ i, X i x) ≤ ∑ i, exp (t * X i x) := by
      obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => X i x)
      exact e ▸ Finset.single_le_sum (f := fun i => exp (t * X i x)) (fun _ _ => (exp_pos _).le) (Finset.mem_univ i)
    have int : Integrable (fun x => exp (t * ⨆ i, X i x)) μ :=
      sum.mono' (continuous_exp.comp_aestronglyMeasurable (hi.const_mul t).1) (.of_forall fun x => by simpa using le x)
    rw [← exp_le_exp, exp_add, exp_log (by linarith), ← integral_const_mul]
    calc _ ≤ ∫ x, exp (t * ⨆ i, X i x) ∂μ := exp_integral_le (hi.const_mul t) int
      _ ≤ ∑ i, ∫ x, exp (t * X i x) ∂μ :=
          (integral_mono int sum le).trans_eq (integral_finsetSum _ fun i _ => (h i).integrable_exp_mul t)
      _ ≤ ∑ _ : ι, exp (s ^ 2 * t ^ 2 / 2) := Finset.sum_le_sum fun i _ => by simpa [mgf] using (h i).mgf_le t
      _ = _ := by simp
  have log_card_nonneg := log_nonneg hm
  rcases le_total (∫ x, ⨆ i, X i x ∂μ) 0 with sign | sign
  · exact sign.trans (by positivity)
  have discr :=
    discrim_le_zero (a := (s : ℝ) ^ 2 / 2) (b := -∫ x, ⨆ i, X i x ∂μ) (c := log (Fintype.card ι)) fun t => by
    rcases le_or_gt t 0 with ht | ht
    · nlinarith [mul_nonneg (sq_nonneg (s : ℝ)) (mul_self_nonneg t)]
    · linarith [jensen t ht]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  rw [discrim] at discr
  linarith

end QL
