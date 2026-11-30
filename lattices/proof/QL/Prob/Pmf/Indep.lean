/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Uniform
import Mathlib.MeasureTheory.Integral.Pi

/-! # Means and probabilities for independent samples -/

public section

open MeasureTheory
open scoped ENNReal

namespace PMF

variable {α ι : Type*} [Fintype ι] (μ : ι → PMF α)

/-- The law of independent samples is the product measure. -/
theorem toMeasure_pi {α : ι → Type*} [∀ i, MeasurableSpace (α i)] (μ : ∀ i, PMF (α i)) :
    (pi μ).toMeasure = Measure.pi fun i => (μ i).toMeasure := by
  refine (Measure.pi_eq fun A hA => ?_).symm
  rw [toMeasure_apply_eq_toOuterMeasure_apply _ (.univ_pi hA), ← ofReal_pr, pr_pi_univ_pi,
    ENNReal.ofReal_prod_of_nonneg fun i _ => pr_nonneg ..]
  exact Finset.prod_congr rfl fun i _ => by rw [ofReal_pr, toMeasure_apply_eq_toOuterMeasure_apply _ (hA i)]

theorem tsum_pi_mul_prod (f : ι → α → ℝ≥0∞) : ∑' x, pi μ x * ∏ i, f i (x i) = ∏ i, ∑' a, μ i a * f i a := by
  simp only [pi_apply, ← Finset.prod_mul_distrib, tsum_prod fun i a => μ i a * f i a]

/-- The expectation of a product of independent factors, with real or complex values. -/
theorem tsum_pi_smul_prod {𝕜 : Type*} [RCLike 𝕜] (f : ι → α → 𝕜) :
    ∑' x, (pi μ).real x • ∏ i, f i (x i) = ∏ i, ∑' a, (μ i).real a • f i a := by
  let : MeasurableSpace α := ⊤
  simp only [← integral_toMeasure, toMeasure_pi, integral_fintype_prod_eq_prod]

theorem ex_pi_prod (f : ι → α → ℝ) : ((pi μ).expectation fun x => ∏ i, f i (x i)) = ∏ i, (μ i).expectation (f i) :=
  tsum_pi_smul_prod μ f

theorem ex_pi_apply (i : ι) (f : α → ℝ) : ((pi μ).expectation fun x => f (x i)) = (μ i).expectation f := by
  rw [← map_pi_apply μ i, ex_map_eq]

section
open Function
variable [DecidableEq ι] {μ} {B : Set (ι → α)} {c : ℝ}

/-- A bound that holds for all values of the coordinates other than `i`. -/
theorem pr_pi_le_of_update (i : ι) (h : ∀ x, (μ i).prob {a | update x i a ∈ B} ≤ c) : (pi μ).prob B ≤ c := by
  rw [pi_eq_bind_map_update μ i]
  exact pr_bind_le_of_forall fun x _ => (pr_map ..).trans_le (h x)

end

theorem pr_samples_forall {α : Type} (μ : PMF α) (n : ℕ) (A : Set α) :
    (μ.samples n).prob {l | ∀ a ∈ l, a ∈ A} = μ.prob A ^ n := by
  rw [samples, pr_map, ← Fin.prod_const, ← pr_pi_forall]
  exact congrArg _ (by ext; simp)

theorem pr_samples_exists_le {α : Type} (μ : PMF α) (n : ℕ) (A : Set α) :
    (μ.samples n).prob {l | ∃ a ∈ l, a ∈ A} ≤ n * μ.prob A := by
  rw [samples, pr_map]
  simpa [Set.preimage] using pr_pi_exists_le (fun _ : Fin n => μ) fun _ => A

end PMF
