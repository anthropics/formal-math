/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.TwoSteps
import Mathlib.Probability.Independence.Integration
import QL.Prob.Pmf.Indep
import QL.Analysis.Measure.Integrable

/-! # Second moments of sums of independent variables -/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace MeasureTheory

variable {ι E : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)] {μ : ∀ i, Measure (α i)}
  [∀ i, IsProbabilityMeasure (μ i)] [NormedAddCommGroup E] {X : ∀ i, α i → E} (hX : ∀ i, MemLp (X i) 2 (μ i))
include hX

theorem memLp_pi_sum : MemLp (fun x : ∀ i, α i => ∑ i, X i (x i)) 2 (Measure.pi μ) :=
  memLp_finsetSum _ fun i _ => (hX i).comp_measurePreserving (measurePreserving_eval μ i)

/-- The variances of independent vectors add up; the second moment about `c` is the variance plus the squared bias. -/
theorem integral_pi_norm_sum_sub_sq [InnerProductSpace ℝ E] [CompleteSpace E] (c : E) :
    ∫ x, ‖∑ i, X i (x i) - c‖ ^ 2 ∂Measure.pi μ =
      ∑ i, (∫ y, ‖X i y‖ ^ 2 ∂μ i - ‖∫ y, X i y ∂μ i‖ ^ 2) + ‖∑ i, ∫ y, X i y ∂μ i - c‖ ^ 2 := by
  classical
  have term (i) : MemLp (fun x : ∀ i, α i => X i (x i)) 2 (Measure.pi μ) :=
    (hX i).comp_measurePreserving (measurePreserving_eval μ i)
  have mean (i) : ∫ x, X i (x i) ∂Measure.pi μ = ∫ y, X i y ∂μ i := integral_comp_eval (hX i).aestronglyMeasurable
  have integrable (i j) : Integrable (fun x : ∀ i, α i => ⟪X i (x i), X j (x j)⟫_ℝ) (Measure.pi μ) :=
    (term i).integrable_inner (term j)
  have covariance (i j) : ∫ x, ⟪X i (x i), X j (x j)⟫_ℝ ∂Measure.pi μ = ⟪∫ y, X i y ∂μ i, ∫ y, X j y ∂μ j⟫_ℝ +
      if i = j then ∫ y, ‖X i y‖ ^ 2 ∂μ i - ‖∫ y, X i y ∂μ i‖ ^ 2 else 0 := by
    split_ifs with same
    · subst same
      simpa using integral_comp_eval (f := fun y => ‖X i y‖ ^ 2) (μ := μ) ((hX i).aestronglyMeasurable.norm.pow 2)
    · rw [add_zero, ← mean, ← mean]
      exact ((iIndepFun_pi (μ := μ) fun _ => aemeasurable_id).indepFun same).integral_bilin_comp_comp
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable
        ((measurePreserving_eval μ i).map_eq ▸ (hX i).integrable one_le_two)
        ((measurePreserving_eval μ j).map_eq ▸ (hX j).integrable one_le_two) (innerSL ℝ)
  have square : ∫ x, ‖∑ i, X i (x i)‖ ^ 2 ∂Measure.pi μ =
      ‖∑ i, ∫ y, X i y ∂μ i‖ ^ 2 + ∑ i, (∫ y, ‖X i y‖ ^ 2 ∂μ i - ‖∫ y, X i y ∂μ i‖ ^ 2) := by
    simp only [← real_inner_self_eq_norm_sq (∑ _, _), sum_inner, inner_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => integrable j i]
    simp [integral_finsetSum _ fun j _ => integrable j _, covariance, Finset.sum_add_distrib]
  have sum := (memLp_pi_sum hX).integrable one_le_two
  simp only [norm_sub_sq_real, ← real_inner_comm _ c]
  have sum_sq := (memLp_pi_sum hX).integrable_norm_pow two_ne_zero
  have cross := (sum.const_inner (𝕜 := ℝ) c).const_mul 2
  rw [integral_add (by exact sum_sq.sub cross) (integrable_const _), integral_sub sum_sq cross, square,
    integral_const_mul, integral_inner sum, integral_finsetSum _ fun i _ => (term i).integrable one_le_two]
  simp [mean]
  ring

omit hX in
/-- A sum of `m` independent differences of independent copies. -/
theorem integral_sum_sub_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {g : α → ℝ}
    (hg : MemLp g 2 μ) (m : ℕ) :
    Integrable (fun x : (Fin m → α) × (Fin m → α) => (∑ i, g (x.1 i) - ∑ i, g (x.2 i)) ^ 2)
        ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) ∧
      ∫ x : (Fin m → α) × (Fin m → α), (∑ i, g (x.1 i) - ∑ i, g (x.2 i)) ^ 2
        ∂(Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ) ≤ 2 * m * ∫ x, g x ^ 2 ∂μ := by
  have sum := memLp_pi_sum fun _ : Fin m => hg
  have int := ((sum.comp_fst (Measure.pi fun _ => μ)).sub (sum.comp_snd _)).integrable_sq
  have about (c : ℝ) : ∫ x : Fin m → α, (∑ i, g (x i) - c) ^ 2 ∂(Measure.pi fun _ => μ) =
      m * (∫ x, g x ^ 2 ∂μ - (∫ x, g x ∂μ) ^ 2) + (c - m * ∫ x, g x ∂μ) ^ 2 := by
    simpa [mul_sub, sub_sq_comm c] using integral_pi_norm_sum_sub_sq (fun _ : Fin m => hg) c
  refine ⟨int, (integral_prod_symm _ int).trans_le ?_⟩
  simp only [Pi.sub_apply, about]
  rw [integral_add (integrable_const _) (by exact (sum.sub (memLp_const _)).integrable_sq), about]
  simp
  nlinarith [sq_nonneg (∫ x, g x ∂μ), m.cast_nonneg (α := ℝ)]

end MeasureTheory
