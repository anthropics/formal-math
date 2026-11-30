/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Linear
import QL.Analysis.Measure.Inequalities
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-! # Inequalities for expectations -/

public section

open MeasureTheory
open scoped ENNReal

namespace PMF

variable {α : Type*} {μ : PMF α} {f g : α → ℝ} {c d : ℝ} {A S : Set α}

/-! ## Good and bad events -/

/-- Outside `S`, `f ≤ g`; on `S`, `f ≤ g + c`. -/
theorem ex_le_ex_add_mul_pr (hS : ∀ a ∈ μ.support, a ∈ S → f a ≤ g a + c) (h : ∀ a ∈ μ.support, a ∉ S → f a ≤ g a)
    (hf : μ.HasEx f := by bdd) (hg : μ.HasEx g := by bdd) : μ.expectation f ≤ μ.expectation g + c * μ.prob S := by
  rw [mul_comm, ← ex_indicator_const, ← HasEx.ex_add]
  refine ex_le_ex fun a ha => ?_
  by_cases e : a ∈ S
  exacts [by simpa [e] using hS a ha e, by simpa [e] using h a ha e]

theorem ex_le_ex_add_pr (h1 : ∀ a, f a ≤ 1) (h0 : ∀ a, 0 ≤ g a) (h : ∀ a ∈ μ.support, a ∉ S → f a ≤ g a)
    (hf : μ.HasEx f := by bdd) (hg : μ.HasEx g := by bdd) : μ.expectation f ≤ μ.expectation g + μ.prob S := by
  simpa using ex_le_ex_add_mul_pr (c := 1) (fun a _ _ => (h1 a).trans (le_add_of_nonneg_left (h0 a))) h

theorem ex_le_add_pr (h1 : ∀ a, f a ≤ 1) (hd : 0 ≤ d) (h : ∀ a ∈ μ.support, a ∉ S → f a ≤ d)
    (hf : μ.HasEx f := by bdd) : μ.expectation f ≤ d + μ.prob S := by
  simpa using ex_le_ex_add_pr h1 (fun _ => hd) h

theorem ex_le_mul_pr (hS : ∀ a ∈ μ.support, a ∈ S → f a ≤ c) (h : ∀ a ∈ μ.support, a ∉ S → f a ≤ 0)
    (hf : μ.HasEx f := by bdd) : μ.expectation f ≤ c * μ.prob S := by
  simpa using ex_le_ex_add_mul_pr (g := fun _ => 0) (by simpa using hS) h

/-- Markov's inequality. -/
theorem mul_pr_le_ex (h0 : ∀ a ∈ μ.support, 0 ≤ f a) (h : ∀ a ∈ μ.support, a ∈ A → c ≤ f a) (hf : μ.HasEx f := by bdd) :
    c * μ.prob A ≤ μ.expectation f := by
  rw [mul_comm, ← ex_indicator_const]
  exact ex_le_ex fun a ha => Set.indicator_apply_le' (h a ha) fun _ => h0 a ha

/-- The form used for tail bounds: `f ≥ 0` and `f ≥ 1` on the event. -/
theorem pr_le_ex (μ : PMF α) (hf : μ.HasEx f) (h0 : ∀ a, 0 ≤ f a) (h : ∀ a ∈ A, 1 ≤ f a) : μ.prob A ≤ μ.expectation f :=
  (one_mul _).ge.trans (mul_pr_le_ex (fun a _ => h0 a) (fun a _ => h a) hf)

@[inherit_doc mul_pr_le_ex]
theorem pr_le_ex_div (h0 : ∀ a ∈ μ.support, 0 ≤ f a) (hc : 0 < c) (hf : μ.HasEx f := by bdd) :
    μ.prob {a | c ≤ f a} ≤ μ.expectation f / c :=
  (le_div_iff₀' hc).2 (mul_pr_le_ex h0 fun _ _ => id)

/-- The converse of Markov's inequality for a bounded function: large values are likely. -/
theorem ex_sub_le_pr (μ : PMF α) (hf : ∀ a, |f a| ≤ 1) (hd : 0 ≤ d) : μ.expectation f - d ≤ μ.prob {a | d ≤ f a} :=
  sub_le_iff_le_add'.2 (ex_le_add_pr (fun a => le_of_abs_le (hf a)) hd fun _ _ h => le_of_not_ge h)

/-! ## The inequalities of Cauchy-Schwarz and Jensen -/

theorem ex_mul_sq_le (hf : μ.HasEx fun a => f a ^ 2 := by bdd) (hg : μ.HasEx fun a => g a ^ 2 := by bdd) :
    μ.expectation (fun a => f a * g a) ^ 2 ≤ μ.expectation (fun a => f a ^ 2) * μ.expectation fun a => g a ^ 2 := by
  let : MeasurableSpace α := ⊤
  simpa only [integral_eq_ex] using sq_integral_mul_le (μ.memLp_two_iff.2 hf) (μ.memLp_two_iff.2 hg)

theorem sq_ex_le (hf : μ.HasEx fun a => f a ^ 2 := by bdd) : μ.expectation f ^ 2 ≤ μ.expectation fun a => f a ^ 2 := by
  simpa using ex_mul_sq_le (g := fun _ => 1) hf

theorem ex_sqrt_le (h0 : ∀ a, 0 ≤ f a) (hf : μ.HasEx f := by bdd) :
    (μ.expectation fun a => √(f a)) ≤ √(μ.expectation f) := by
  have := sq_ex_le (μ := μ) (f := fun a => √(f a)) (by simpa only [Real.sq_sqrt (h0 _)])
  exact Real.le_sqrt_of_sq_le (by simpa only [Real.sq_sqrt (h0 _)] using this)

/-- The Cauchy-Schwarz inequality for the part of an expectation on an event. -/
theorem sq_ex_indicator_le (A : Set α) (hf : μ.HasEx fun a => f a ^ 2 := by bdd) :
    μ.expectation (A.indicator f) ^ 2 ≤ (μ.expectation fun a => f a ^ 2) * μ.prob A := by
  have sq : (fun a => A.indicator (1 : α → ℝ) a ^ 2) = A.indicator 1 := funext fun a => by by_cases a ∈ A <;> simp [*]
  have mul : (fun a => f a * A.indicator 1 a) = A.indicator f := funext fun a => by by_cases a ∈ A <;> simp [*]
  simpa only [sq, mul, ex_indicator_one] using ex_mul_sq_le (g := A.indicator 1) hf

/-- Jensen's inequality. -/
theorem ex_le_of_concaveOn {s : Set ℝ} {φ : ℝ → ℝ} (hφ : ConcaveOn ℝ s φ) (hc : ContinuousOn φ s) (hs : IsClosed s)
    (h : ∀ a ∈ μ.support, f a ∈ s) (hf : μ.HasEx f := by bdd) (hg : μ.HasEx fun a => φ (f a) := by bdd) :
    (μ.expectation fun a => φ (f a)) ≤ φ (μ.expectation f) := by
  let : MeasurableSpace α := ⊤
  simp only [← integral_eq_ex]
  exact hφ.le_map_integral hc hs (μ.ae_of_support h) (μ.integrable_iff_summable.2 hf) (μ.integrable_iff_summable.2 hg)

/-- Jensen's inequality for the exponential function. -/
theorem exp_ex_le (hf : μ.HasEx f := by bdd) (hexp : μ.HasEx fun a => Real.exp (f a) := by bdd) :
    Real.exp (μ.expectation f) ≤ μ.expectation fun a => Real.exp (f a) := by
  let : MeasurableSpace α := ⊤
  simpa only [integral_eq_ex] using exp_integral_le (μ.integrable_iff_summable.2 hf) (μ.integrable_iff_summable.2 hexp)

end PMF
