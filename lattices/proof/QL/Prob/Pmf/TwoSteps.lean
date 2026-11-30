/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Inequalities

/-! # Experiments in two steps -/

public section

namespace PMF

variable {α β γ : Type*} {μ : PMF α} {c d : ℝ} {S : Set α} {B : Set β}

private theorem summable_pair {κ : α → PMF β} {f : β → ℝ} (hf : (μ.bind κ).HasEx f) :
    Summable fun p : α × β => μ.real p.1 * (κ p.1).real p.2 * f p.2 := by
  have nonneg (p : β × α) : 0 ≤ μ.real p.2 * (κ p.2).real p.1 * |f p.1| :=
    mul_nonneg (mul_nonneg (real_nonneg ..) (real_nonneg ..)) (abs_nonneg _)
  have inner (b) : μ.HasEx fun a => (κ a).real b := by bdd
  have := (summable_prod_of_nonneg nonneg).2 ⟨fun b => (inner b).mul_right |f b|, by
    simpa only [HasEx, tsum_mul_right, real_bind, expectation] using hf.abs⟩
  exact .of_norm (by simpa [abs_of_nonneg (real_nonneg ..)] using this.prod_symm)

theorem HasEx.ex_bind {κ : α → PMF β} {f : β → ℝ} (hf : (μ.bind κ).HasEx f := by bdd) :
    (μ.bind κ).expectation f = μ.expectation fun a => (κ a).expectation f := by
  simp only [expectation, real_bind, ← tsum_mul_right, ← tsum_mul_left, ← mul_assoc]
  exact Summable.tsum_comm (f := fun a b => μ.real a * (κ a).real b * f b) (summable_pair hf)

theorem HasEx.bind {κ : α → PMF β} {f : β → ℝ} (h : ∀ a, (κ a).HasEx f)
    (h' : μ.HasEx fun a => (κ a).expectation fun b => |f b|) : (μ.bind κ).HasEx f := by
  have nonneg (p : α × β) : 0 ≤ μ.real p.1 * (κ p.1).real p.2 * |f p.2| :=
    mul_nonneg (mul_nonneg (real_nonneg ..) (real_nonneg ..)) (abs_nonneg _)
  have := (summable_prod_of_nonneg nonneg).2 ⟨fun a => by simpa only [mul_assoc] using (h a).abs.mul_left (μ.real a), by
    simpa only [HasEx, mul_assoc, tsum_mul_left, expectation] using h'⟩
  refine of_le (g := fun b => |f b|) ?_ fun _ _ => le_rfl
  simpa only [HasEx, Prod.swap, tsum_mul_right, real_bind, expectation] using this.prod_symm.prod

theorem Bdd.ex_comm {ν : PMF β} {f : α → β → ℝ} (hf : Bdd fun p : α × β => f p.1 p.2 := by bdd) :
    (μ.expectation fun a => ν.expectation (f a)) = ν.expectation fun b => μ.expectation (f · b) := by
  have := congrArg (PMF.expectation · fun p : α × β => f p.1 p.2) (μ.bind_comm ν fun a b => pure (a, b))
  simpa only [(HasEx.of_bdd hf).ex_bind, ex_pure] using this

variable {k : α → PMF β}

theorem pr_bind_le_of_forall (h : ∀ a ∈ μ.support, (k a).prob B ≤ c) : (μ.bind k).prob B ≤ c :=
  (μ.pr_bind k B).trans_le (ex_le h)

theorem le_pr_bind_of_forall (h : ∀ a ∈ μ.support, c ≤ (k a).prob B) : c ≤ (μ.bind k).prob B :=
  (le_ex h).trans_eq (μ.pr_bind k B).symm

/-- The first step is bad, or the second one fails. -/
theorem pr_bind_le_add_pr (hc : 0 ≤ c) (h : ∀ a ∈ μ.support, a ∉ S → (k a).prob B ≤ c) :
    (μ.bind k).prob B ≤ c + μ.prob S :=
  (μ.pr_bind k B).trans_le (ex_le_add_pr (fun _ => pr_le_one ..) hc h)

theorem pr_bind_le_add (hS : μ.prob S ≤ d) (hc : 0 ≤ c) (h : ∀ a ∈ μ.support, a ∉ S → (k a).prob B ≤ c) :
    (μ.bind k).prob B ≤ d + c := by
  linarith [pr_bind_le_add_pr hc h]

/-- Two cases for the first step of an experiment. -/
theorem pr_bind_le (μ : PMF α) (f : α → PMF β) {B : Set β} {S : Set α} {b c : ℝ}
    (h : ∀ a ∈ S, (f a).prob B ≤ c + b) (h' : ∀ a ∉ S, (f a).prob B ≤ c) : (μ.bind f).prob B ≤ c + b * μ.prob S := by
  simpa [pr_bind] using ex_le_ex_add_mul_pr (μ := μ) (g := fun _ => c) (fun a _ => h a) fun a _ => h' a

/-- The first step falls into `S`, and then the second step succeeds. -/
theorem le_pr_bind (μ : PMF α) (f : α → PMF β) {B : Set β} {S : Set α} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ a ∈ S, 1 - δ ≤ (f a).prob B) : μ.prob S - δ ≤ (μ.bind f).prob B := by
  have := pr_bind_le_add_pr (μ := μ) (B := Bᶜ) (S := Sᶜ) hδ fun a _ ha => by
    linarith [(f a).pr_compl B, h a (not_not.1 ha)]
  rw [pr_compl, pr_compl] at this
  linarith

theorem mul_pr_le_pr_bind (h : ∀ a ∈ μ.support, a ∈ S → c ≤ (k a).prob B) : c * μ.prob S ≤ (μ.bind k).prob B :=
  (mul_pr_le_ex (fun _ _ => pr_nonneg ..) h).trans_eq (μ.pr_bind k B).symm

/-- Two experiments with the same first step. -/
theorem pr_bind_le_pr_bind_add {k' : α → PMF γ} {C : Set γ} (h : ∀ a ∈ μ.support, (k a).prob B ≤ (k' a).prob C + c) :
    (μ.bind k).prob B ≤ (μ.bind k').prob C + c := by
  simpa only [pr_bind] using ex_le_ex_add h

end PMF
