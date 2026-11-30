/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Probability
import QL.Prob.Distance.Rules
public import PaperDetails.Common.Probability
import QL.Prob.Pmf.FoldlM

/-! # Repetition until the first success -/

public section

open Finset

namespace PMF

variable {α : Type} (μ ν : PMF (Option α)) (n : ℕ)

@[pmf] theorem tries_zero : μ.tries 0 = pure none := by simp [tries, pmf]

@[pmf] theorem tries_succ : μ.tries (n + 1) = μ.bind fun o => o.elim (μ.tries n) fun a => pure (some a) := by
  simp only [tries, pmf]
  exact congrArg _ (funext fun o => by cases o <;> simp [pmf])

theorem tries_none : μ.tries n none = μ none ^ n := by
  induction n with
  | zero => simp [pmf]
  | succ n ih =>
    rw [tries_succ, bind_apply, tsum_eq_single none (by rintro (_ | _) <;> simp), pow_succ', ← ih]
    rfl

theorem tries_some (a : α) : μ.tries n (some a) = μ (some a) * ∑ j ∈ range n, μ none ^ j := by
  classical
  induction n with
  | zero => simp [pmf]
  | succ n ih =>
    rw [tries_succ, bind_apply, tsum_eq_sum (s := {none, some a}) (by rintro (_ | _) <;> simp +contextual [eq_comm])]
    simp [ih, geom_sum_succ, mul_add, mul_left_comm]

theorem real_tries_some (a : α) : (μ.tries n).real (some a) = μ.real (some a) * ∑ j ∈ range n, μ.real none ^ j := by
  simp [real, tries_some, ENNReal.toReal_sum, μ.apply_ne_top]

theorem real_tries_none : (μ.tries n).real none = μ.real none ^ n := by rw [real, tries_none, ENNReal.toReal_pow, real]

theorem mem_support_tries {μ : PMF (Option α)} {n a} (h : some a ∈ (μ.tries n).support) : some a ∈ μ.support :=
  left_ne_zero_of_mul ((μ.tries_some n a).symm.trans_ne h)

theorem tv_tries_le : (μ.tries n).totalVariation (ν.tries n) ≤ n * μ.totalVariation ν :=
  (tv_map_le ..).trans (tv_samples_le le_rfl n)

/-- The trials are replaced in turn; those before the one that is replaced have the law `ν`. -/
theorem tv_tries_le_sum :
    (μ.tries n).totalVariation (ν.tries n) ≤ ∑ j ∈ range n, ν.real none ^ j * μ.totalVariation ν := by
  induction n with
  | zero => simp [pmf]
  | succ i ih =>
    rw [tv_comm, sum_range_succ', pow_zero, one_mul, tries_succ, tries_succ]
    refine (tv_bind_bind ..).trans ((add_comm ..).trans_le (add_le_add ?_ (ν.tv_comm μ).le))
    rw [expectation, tsum_eq_single none fun r hr => by cases r <;> simp_all]
    simp only [pow_succ', mul_assoc, ← mul_sum, Option.elim_none]
    exact mul_le_mul_of_nonneg_left ((tv_comm ..).trans_le ih) (ν.real_nonneg _)

variable {μ} {κ : PMF α} {c : ℝ}

theorem real_none_eq (h : ∀ y, μ.real (some y) = c * κ.real y) : μ.real none = 1 - c := by
  have range_some : {none}ᶜ = Set.range (some : α → _) := Set.ext fun o => by cases o <;> simp
  have success : μ.prob {none}ᶜ = c := by
    rw [range_some, pr_eq_tsum_subtype, tsum_range _ (Option.some_injective _)]
    simp [h, tsum_mul_left, κ.hasSum_real.tsum_eq]
  rw [← success, pr_compl, pr_singleton, sub_sub_cancel]

/-- Rejection sampling: a trial returns `y` with probability `c κ(y)`. -/
theorem tv_tries_map_some_le (h : ∀ y, μ.real (some y) = c * κ.real y) :
    (μ.tries n).totalVariation (κ.map some) ≤ μ.real none ^ n := by
  refine tv_le_of_real_le ?_
  rintro (_ | y)
  · simp [real_map, real_nonneg]
  · rw [real_tries_some, h, real_map_of_injective _ (Option.some_injective _), ← mul_neg_geom_sum, real_none_eq h]
    exact le_of_eq (by ring)

@[inherit_doc tv_tries_map_some_le]
theorem tv_tries_getD_le (h : ∀ y, μ.real (some y) = c * κ.real y) (d : α) :
    ((μ.tries n).map (·.getD d)).totalVariation κ ≤ μ.real none ^ n := by
  have some_getD : (κ.map some).map (·.getD d) = κ := (map_comp ..).trans κ.map_id
  exact (congrArg _ some_getD).ge.trans ((tv_map_le ..).trans (tv_tries_map_some_le n h))

end PMF
