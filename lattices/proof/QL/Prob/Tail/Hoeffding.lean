/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.Probability.Moments.SubGaussian
import QL.Prob.Pmf.Indep
public import QL.Prob.Pmf.TwoSteps
import QL.Prob.Measure.Bounded

/-! # Hoeffding's inequality -/

public section

open MeasureTheory ProbabilityTheory Real

namespace MeasureTheory.Measure

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] {t : ℝ}

variable (μ : ι → Measure α) [∀ i, IsProbabilityMeasure (μ i)] {f : ι → α → ℝ} {a b : ι → ℝ}

/-- Hoeffding's inequality, upper tail. -/
theorem real_pi_le_sum (hf : ∀ i, Measurable (f i)) (h : ∀ i, ∀ᵐ x ∂μ i, f i x ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ ∑ i, (f i (x i) - ∫ y, f i y ∂μ i)} ≤ exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  have hE (i) : ∫ x, f i (x i) ∂Measure.pi μ = ∫ y, f i y ∂μ i := integral_comp_eval (hf i).aestronglyMeasurable
  have H := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := Finset.univ)
    (iIndepFun_pi (μ := μ) (X := fun i x => f i x - ∫ y, f i y ∂μ i) fun i => ((hf i).sub_const _).aemeasurable)
    (fun i _ => hE i ▸ hasSubgaussianMGF_of_mem_Icc (X := fun x : ι → α => f i (x i))
      ((hf i).comp (measurable_pi_apply i)).aemeasurable
      ((measurePreserving_eval μ i).quasiMeasurePreserving.ae (h i))) ht
  refine H.trans_eq (congrArg _ ?_)
  simp only [NNReal.coe_sum, NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, div_pow, sq_abs,
    NNReal.coe_ofNat, ← Finset.sum_div]
  field_simp

/-- Hoeffding's inequality, lower tail. -/
theorem real_pi_sum_le (hf : ∀ i, Measurable (f i)) (h : ∀ i, ∀ᵐ x ∂μ i, f i x ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | ∑ i, (f i (x i) - ∫ y, f i y ∂μ i) ≤ -t} ≤ exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  simpa only [integral_neg, neg_sub_neg, le_neg (a := ∑ _, _), ← Finset.sum_neg_distrib, neg_sub] using
    real_pi_le_sum μ (f := fun i x => -f i x) (a := fun i => -b i) (b := fun i => -a i) (fun i => (hf i).neg)
      (fun i => (h i).mono fun x hx => ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩) ht

/-- Hoeffding's inequality, both tails. -/
theorem real_pi_le_abs_sum (hf : ∀ i, Measurable (f i)) (h : ∀ i, ∀ᵐ x ∂μ i, f i x ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |∑ i, (f i (x i) - ∫ y, f i y ∂μ i)|} ≤
      2 * exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  grw [measureReal_le_abs_le, real_pi_le_sum μ hf h ht, real_pi_sum_le μ hf h ht, two_mul]

end MeasureTheory.Measure

namespace PMF

variable {α ι : Type*} [Fintype ι] (μ : ι → PMF α) {f : ι → α → ℝ} {a b : ι → ℝ} {t : ℝ}

private theorem pr_pi_sum_mem [MeasurableSpace α] [DiscreteMeasurableSpace α] {S : Set ℝ} (hS : MeasurableSet S) :
    (pi μ).prob {x | ∑ i, (f i (x i) - (μ i).expectation (f i)) ∈ S} =
      (Measure.pi fun i => (μ i).toMeasure).real {x | ∑ i, (f i (x i) - ∫ y, f i y ∂(μ i).toMeasure) ∈ S} := by
  simp only [integral_eq_ex, ← toMeasure_pi]
  exact (real_toMeasure _ (hS.preimage (by fun_prop))).symm

/-- Hoeffding's inequality, upper tail. -/
theorem pr_pi_le_sum (h : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    (pi μ).prob {x | t ≤ ∑ i, (f i (x i) - (μ i).expectation (f i))} ≤ exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) :=
  letI : MeasurableSpace α := ⊤
  (pr_pi_sum_mem μ measurableSet_Ici).trans_le
    (Measure.real_pi_le_sum _ (fun _ => .of_discrete) (fun i => .of_forall (h i)) ht)

/-- Hoeffding's inequality, lower tail. -/
theorem pr_pi_sum_le (h : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    (pi μ).prob {x | ∑ i, (f i (x i) - (μ i).expectation (f i)) ≤ -t} ≤ exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) :=
  letI : MeasurableSpace α := ⊤
  (pr_pi_sum_mem μ measurableSet_Iic).trans_le
    (Measure.real_pi_sum_le _ (fun _ => .of_discrete) (fun i => .of_forall (h i)) ht)

/-- Hoeffding's inequality, both tails. -/
theorem pr_pi_le_abs_sum (h : ∀ i x, f i x ∈ Set.Icc (a i) (b i)) (ht : 0 ≤ t) :
    (pi μ).prob {x | t ≤ |∑ i, (f i (x i) - (μ i).expectation (f i))|} ≤
      2 * exp (-2 * t ^ 2 / ∑ i, (b i - a i) ^ 2) := by
  grw [pr_le_abs_le, pr_pi_le_sum μ h ht, pr_pi_sum_le μ h ht, two_mul]

open Classical in
/-- Hoeffding's inequality for the number of samples that fall into the sets `A i`, lower tail. -/
theorem pr_pi_card_le (A : ι → Set α) (ht : 0 ≤ t) :
    (pi μ).prob {x | (Finset.univ.filter fun i => x i ∈ A i).card ≤ ∑ i, (μ i).prob (A i) - t} ≤
      exp (-2 * t ^ 2 / Fintype.card ι) := by
  have H := pr_pi_sum_le μ (f := fun i => (A i).indicator 1) (a := 0) (b := 1)
    (fun i => (A i).indicator_one_mem_Icc) ht
  simp only [ex_indicator_one, Finset.sum_sub_distrib, Set.indicator_apply, Pi.one_apply, Finset.sum_boole] at H
  simpa [sub_le_iff_le_add, neg_add_eq_sub] using H

open Classical in
/-- The fraction of the samples that fall into sets of probability `p`, both tails. -/
theorem pr_pi_le_abs_fraction [Nonempty ι] {A : ι → Set α} {p : ℝ} (hA : ∀ i, (μ i).prob (A i) = p) (ht : 0 ≤ t) :
    (pi μ).prob {x | t ≤ |(Finset.univ.filter fun i => x i ∈ A i).card / Fintype.card ι - p|} ≤
      2 * exp (-2 * t ^ 2 * Fintype.card ι) := by
  have card_pos : (0 : ℝ) < Fintype.card ι := mod_cast Fintype.card_pos
  have H := pr_pi_le_abs_sum μ (f := fun i => (A i).indicator 1) (a := 0) (b := 1) (t := t * Fintype.card ι)
    (fun i => (A i).indicator_one_mem_Icc) (by positivity)
  simp only [ex_indicator_one, Finset.sum_sub_distrib, Set.indicator_apply, Pi.one_apply, Finset.sum_boole, hA] at H
  refine (pr_mono _ fun x hx => ?_).trans (H.trans_eq (by simp; field_simp))
  rw [Set.mem_ofPred_eq, div_sub' card_pos.ne', abs_div, abs_of_pos card_pos, le_div_iff₀ card_pos] at hx
  simpa using hx

/-! ## Sums over samples -/

variable {α : Type} (μ : PMF α) {f : α → ℝ} {lo hi c : ℝ} (m : ℕ)

/-- Hoeffding's inequality for `m` samples when the mean is at most `c` (AR05 (2)). -/
theorem pr_samples_le_sum (mem : ∀ a, f a ∈ Set.Icc lo hi) (mean : μ.expectation f ≤ c) (ht : 0 ≤ t) :
    (μ.samples m).prob {l | m * (c + t) ≤ (l.map f).sum} ≤ exp (-2 * t ^ 2 * m / (hi - lo) ^ 2) := by
  have exponent : -2 * (m * t) ^ 2 / ∑ _ : Fin m, (hi - lo) ^ 2 = -2 * t ^ 2 * m / (hi - lo) ^ 2 := by
    rcases m.eq_zero_or_pos with rfl | hm
    · simp
    · simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      rw [← div_div]
      field_simp
  rw [samples, pr_map, ← exponent]
  refine (pr_mono _ fun x hx => ?_).trans (pr_pi_le_sum (fun _ : Fin m => μ) (fun _ => mem) (by positivity))
  have means_le : m * μ.expectation f ≤ m * c := by gcongr
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hx ⊢
  linarith

/-- The same when the mean is at least `c`. -/
theorem pr_samples_sum_le (mem : ∀ a, f a ∈ Set.Icc lo hi) (mean : c ≤ μ.expectation f) (ht : 0 ≤ t) :
    (μ.samples m).prob {l | (l.map f).sum ≤ m * (c - t)} ≤ exp (-2 * t ^ 2 * m / (hi - lo) ^ 2) := by
  have H := μ.pr_samples_le_sum m (f := fun a => -f a) (lo := -hi) (hi := -lo) (c := -c)
    (fun a => ⟨neg_le_neg (mem a).2, neg_le_neg (mem a).1⟩) (by rwa [ex_neg, neg_le_neg_iff]) ht
  rw [neg_sub_neg] at H
  refine (pr_mono _ fun l hl => ?_).trans H
  have sum_neg : (l.map fun a => -f a).sum = -(l.map f).sum := by rw [List.sum_neg, List.map_map]; rfl
  rw [Set.mem_ofPred_eq] at hl ⊢
  linarith

end PMF
