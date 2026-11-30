/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Pmf.Samples
public import QL.Prob.Tail.Variance

/-! # Chebyshev's inequality: a norm, a number, pairwise independent events -/

public section

/-- Chebyshev's inequality for the norm. -/
theorem MeasureTheory.measureReal_le_norm_le {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SeminormedAddGroup E]
    {X : Ω → E} (hX : Integrable (fun ω => ‖X ω‖ ^ 2) P) {ε : ℝ} (hε : 0 < ε) :
    P.real {ω | ε ≤ ‖X ω‖} ≤ (∫ ω, ‖X ω‖ ^ 2 ∂P) / ε ^ 2 := by
  have markov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω => sq_nonneg _) hX (ε ^ 2)
  simp only [sq_le_sq₀ hε.le (norm_nonneg _)] at markov
  exact (le_div_iff₀' (by positivity)).2 markov

namespace PMF

/-- Chebyshev's inequality. -/
theorem pr_le_abs_le_div {α : Type*} {μ : PMF α} {f : α → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : μ.HasEx fun a => f a ^ 2 := by bdd) : μ.prob {a | t ≤ |f a|} ≤ (μ.expectation fun a => f a ^ 2) / t ^ 2 := by
  simpa only [← sq_le_sq₀ ht.le (abs_nonneg _), sq_abs] using pr_le_ex_div (fun _ _ => sq_nonneg _) (pow_pos ht 2) hf

variable {α : Type} {μ : PMF α} {δ : ℝ}

variable (μ) {ι : Type} {S : Finset ι} {E : ι → α → Prop} {p : ℝ} (one : ∀ i ∈ S, μ.prob {a | E i a} = p)
  (two : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → μ.prob {a | E i a ∧ E j a} = p ^ 2)
include one two

/-- The variance of the number of pairwise independent events that occur. -/
private theorem variance_card [∀ i a, Decidable (E i a)] :
    μ.expectation (fun a => (∑ i ∈ S, ((if E i a then 1 else 0) - p)) ^ 2) = S.card * (p - p ^ 2) := by
  classical
  let X (i : ι) (a : α) : ℝ := (if E i a then 1 else 0) - p
  have covariance (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      μ.expectation (fun a => X i a * X j a) = if i = j then p - p ^ 2 else 0 := by
    simp (disch := bdd) only [X, sub_mul, mul_sub, ite_zero_mul_ite_zero, mul_one, HasEx.ex_sub, ex_mul_const,
      ex_const_mul, ex_const, ex_boole, one i hi, one j hj]
    split_ifs with same
    · simp only [← same, and_self, one i hi]
      ring
    · rw [two i hi j hj same]
      ring
  calc _ = ∑ i ∈ S, ∑ j ∈ S, μ.expectation fun a => X i a * X j a := by
        simp only [sq, Finset.sum_mul_sum, ← Finset.sum_product']
        exact HasEx.ex_sum
    _ = _ := by simp +contextual [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl (covariance i hi), mul_sub]

private theorem pr_card_dev_le_div [∀ i a, Decidable (E i a)] (hδ : 0 < δ) :
    μ.prob {a | δ ≤ |(S.filter (E · a)).card - S.card * p|} ≤ S.card * (p - p ^ 2) / δ ^ 2 := by
  simpa [← μ.variance_card one two] using
    pr_le_abs_le_div (μ := μ) (f := fun a => ∑ i ∈ S, ((if E i a then 1 else 0) - p)) hδ

/-- The number of pairwise independent events that occur is close to its mean. -/
theorem pr_card_dev_le [∀ i a, Decidable (E i a)] (hδ : 0 < δ) :
    μ.prob {a | δ ≤ |(S.filter (E · a)).card - S.card * p|} ≤ S.card / (4 * δ ^ 2) := by
  rw [← div_div, ← mul_one_div (S.card : ℝ)]
  refine (μ.pr_card_dev_le_div one two hδ).trans ?_
  gcongr
  nlinarith [sq_nonneg (p - 1 / 2)]

/-- For the number `Y` of pairwise independent events that occur, `Pr[Y = 0] ≤ 1 / E Y`. -/
theorem mul_pr_forall_not_le (pos : 0 < S.card * p) : S.card * p * μ.prob {a | ∀ i ∈ S, ¬E i a} ≤ 1 := by
  classical
  have chebyshev : μ.prob {a | ∀ i ∈ S, ¬E i a} ≤ S.card * (p - p ^ 2) / (S.card * p) ^ 2 :=
    (μ.pr_mono fun a none => by simp [Finset.filter_eq_empty_iff.2 none, -abs_mul, le_abs_self]).trans
      (μ.pr_card_dev_le_div one two pos)
  rw [le_div_iff₀' (by positivity)] at chebyshev
  refine le_of_mul_le_mul_left ?_ pos
  linarith [mul_nonneg S.card.cast_nonneg (sq_nonneg p)]

end PMF
