/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.ToMeasure

/-! # Expectations: the rules without side conditions -/

public section

open MeasureTheory

namespace PMF

variable {α β : Type*} {μ : PMF α} {f g : α → ℝ} {c : ℝ}

section
variable (μ)

@[simp] theorem ex_const (c : ℝ) : (μ.expectation fun _ => c) = c := by
  rw [expectation, tsum_mul_right, μ.hasSum_real.tsum_eq, one_mul]

@[simp] theorem ex_pure (a : α) (f : α → ℝ) : (pure a).expectation f = f a := by
  rw [expectation, tsum_eq_single a fun b hb => by simp [real, hb]]
  simp [real]

theorem ex_const_mul (c : ℝ) (f : α → ℝ) : (μ.expectation fun a => c * f a) = c * μ.expectation f := by
  simp only [expectation, ← tsum_mul_left, mul_left_comm]

theorem ex_mul_const (f : α → ℝ) (c : ℝ) : (μ.expectation fun a => f a * c) = μ.expectation f * c := by
  simp only [expectation, ← tsum_mul_right, mul_assoc]

theorem ex_div_const (f : α → ℝ) (c : ℝ) : (μ.expectation fun a => f a / c) = μ.expectation f / c :=
  μ.ex_mul_const f c⁻¹

theorem ex_neg (f : α → ℝ) : μ.expectation (fun x => -f x) = -μ.expectation f := by simp [expectation, tsum_neg]

theorem ex_indicator_const (A : Set α) (c : ℝ) : μ.expectation (A.indicator fun _ => c) = μ.prob A * c := by
  rw [pr_eq_tsum, ← tsum_mul_right]
  exact tsum_congr fun x => by by_cases hx : x ∈ A <;> simp [hx]

theorem ex_indicator_one (A : Set α) : μ.expectation (A.indicator 1) = μ.prob A :=
  (μ.ex_indicator_const A 1).trans (mul_one _)

theorem ex_ite (p : α → Prop) [DecidablePred p] (c : ℝ) :
    (μ.expectation fun a => if p a then c else 0) = μ.prob {a | p a} * c := by
  rw [← ex_indicator_const]
  exact congrArg _ (funext fun a => by simp [Set.indicator_apply])

theorem ex_boole (p : α → Prop) [DecidablePred p] : (μ.expectation fun a => if p a then 1 else 0) = μ.prob {a | p a} :=
  (μ.ex_ite p 1).trans (mul_one _)

theorem ex_fintype [Fintype α] (f : α → ℝ) : μ.expectation f = ∑ a, μ.real a * f a := tsum_fintype _

theorem ex_bool (μ : PMF Bool) (f : Bool → ℝ) : μ.expectation f = μ.real true * f true + μ.real false * f false := by
  simp [ex_fintype]

theorem ex_map_eq (g : α → β) (f : β → ℝ) : (μ.map g).expectation f = μ.expectation fun a => f (g a) := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  rw [← integral_eq_ex, ← integral_eq_ex, ← toMeasure_map g μ measurable_from_top,
    integral_map measurable_from_top.aemeasurable measurable_from_top.aestronglyMeasurable]

end

theorem ex_congr (h : ∀ a ∈ μ.support, f a = g a) : μ.expectation f = μ.expectation g :=
  tsum_congr fun a => by by_cases ha : a ∈ μ.support <;> simp [h, real_eq_zero, ha]

theorem ex_nonneg (h : ∀ a, 0 ≤ f a) : 0 ≤ μ.expectation f := tsum_nonneg fun a => mul_nonneg (μ.real_nonneg a) (h a)

theorem real_mul_le (h : ∀ a ∈ μ.support, f a ≤ g a) (a : α) : μ.real a * f a ≤ μ.real a * g a := by
  by_cases ha : a ∈ μ.support
  exacts [mul_le_mul_of_nonneg_left (h a ha) (μ.real_nonneg a), by simp [real_eq_zero ha]]

theorem norm_real_mul (f : α → ℝ) (a : α) : ‖μ.real a * f a‖ = μ.real a * |f a| := by
  rw [norm_mul, Real.norm_of_nonneg (μ.real_nonneg a), Real.norm_eq_abs]

theorem abs_ex_le_of_support (h : ∀ a ∈ μ.support, |f a| ≤ c) : |μ.expectation f| ≤ c :=
  (tsum_of_norm_bounded (μ.hasSum_real.mul_right c) fun a => (norm_real_mul f a).trans_le (real_mul_le h a)).trans_eq
    (one_mul c)

theorem abs_ex_le (μ : PMF α) (hf : ∀ a, |f a| ≤ c) : |μ.expectation f| ≤ c := abs_ex_le_of_support fun a _ => hf a

end PMF
