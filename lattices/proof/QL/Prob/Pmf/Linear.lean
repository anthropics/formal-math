/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Bdd
import QL.Prob.Pmf.Mean

/-! # Expectations: linearity and monotonicity

The side condition `μ.HasEx f` of the rules is found by the tactic `bdd`. -/

public section

open scoped ENNReal BigOperators

namespace PMF

variable {α ι : Type*} {μ : PMF α} {f g : α → ℝ} {c d ε : ℝ}

theorem HasEx.ex_add (hf : μ.HasEx f := by bdd) (hg : μ.HasEx g := by bdd) :
    (μ.expectation fun a => f a + g a) = μ.expectation f + μ.expectation g := by
  simp only [expectation, mul_add, hf.tsum_add hg]

theorem HasEx.ex_sub (hf : μ.HasEx f := by bdd) (hg : μ.HasEx g := by bdd) :
    (μ.expectation fun a => f a - g a) = μ.expectation f - μ.expectation g := by
  simp only [expectation, mul_sub, hf.tsum_sub hg]

theorem HasEx.ex_sum {s : Finset ι} {f : ι → α → ℝ} (hf : ∀ i ∈ s, μ.HasEx (f i) := by intros; bdd) :
    (μ.expectation fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, μ.expectation (f i) := by
  simp only [expectation, Finset.mul_sum, Summable.tsum_finsetSum hf]

theorem HasEx.tsum_mul_ofReal (h0 : ∀ a, 0 ≤ f a) (hf : μ.HasEx f := by bdd) :
    ∑' a, μ a * .ofReal (f a) = .ofReal (μ.expectation f) := PMF.tsum_mul_ofReal h0 hf.hasSum

theorem ex_le_ex (h : ∀ a ∈ μ.support, f a ≤ g a) (hf : μ.HasEx f := by bdd) (hg : μ.HasEx g := by bdd) :
    μ.expectation f ≤ μ.expectation g := hf.tsum_le_tsum (real_mul_le h) hg

theorem ex_le (h : ∀ a ∈ μ.support, f a ≤ c) (hf : μ.HasEx f := by bdd) : μ.expectation f ≤ c :=
  (ex_le_ex h).trans_eq (μ.ex_const c)

theorem le_ex (h : ∀ a ∈ μ.support, c ≤ f a) (hf : μ.HasEx f := by bdd) : c ≤ μ.expectation f :=
  (μ.ex_const c).ge.trans (ex_le_ex h)

theorem ex_mem_Icc (μ : PMF α) (h : ∀ a, f a ∈ Set.Icc c d) : μ.expectation f ∈ Set.Icc c d :=
  ⟨le_ex fun a _ => (h a).1, ex_le fun a _ => (h a).2⟩

theorem ex_le_affine (h : ∀ a ∈ μ.support, f a ≤ c * g a + d) (hf : μ.HasEx f := by bdd) (hg : μ.HasEx g := by bdd) :
    μ.expectation f ≤ c * μ.expectation g + d :=
  (ex_le_ex h).trans_eq (by rw [HasEx.ex_add, ex_const_mul, ex_const])

theorem ex_le_ex_add (h : ∀ a ∈ μ.support, f a ≤ g a + d) (hf : μ.HasEx f := by bdd) (hg : μ.HasEx g := by bdd) :
    μ.expectation f ≤ μ.expectation g + d :=
  (ex_le_ex h).trans_eq (by rw [HasEx.ex_add, ex_const])

theorem HasEx.abs_ex_le (hf : μ.HasEx f := by bdd) : |μ.expectation f| ≤ μ.expectation fun a => |f a| :=
  tsum_of_norm_bounded hf.abs.hasSum fun a => (norm_real_mul f a).le

theorem abs_ex_le_ex (h : ∀ a ∈ μ.support, |f a| ≤ g a) (hg : μ.HasEx g := by bdd) :
    |μ.expectation f| ≤ μ.expectation g :=
  (hg.of_le h).abs_ex_le.trans (ex_le_ex h (hg.of_le h).abs hg)

theorem HasEx.ex_indicator_add_compl (A : Set α) (hf : μ.HasEx f := by bdd) :
    μ.expectation (A.indicator f) + μ.expectation (Aᶜ.indicator f) = μ.expectation f := by
  rw [← HasEx.ex_add]
  exact congrArg _ (A.indicator_self_add_compl f)

theorem abs_ex_sub_ex_le (h : ∀ a ∈ μ.support, |f a - g a| ≤ ε) (hf : μ.HasEx f := by bdd) (hg : μ.HasEx g := by bdd) :
    |μ.expectation f - μ.expectation g| ≤ ε := by
  rw [← hf.ex_sub hg]
  exact abs_ex_le_of_support h

theorem HasEx.abs_ex_sub_le (hf : μ.HasEx f) (c : ℝ) : |μ.expectation f - c| ≤ μ.expectation fun a => |f a - c| := by
  simpa only [hf.ex_sub (const c), ex_const] using (hf.sub (const c)).abs_ex_le

/-- The mean distance from the mean is at most twice the mean distance from any number. -/
theorem HasEx.ex_abs_sub_ex_le (hf : μ.HasEx f) (c : ℝ) :
    (μ.expectation fun a => |f a - μ.expectation f|) ≤ 2 * μ.expectation fun a => |f a - c| := by
  have triangle : (μ.expectation fun a => |f a - μ.expectation f|) ≤
      (μ.expectation fun a => |f a - c|) + |μ.expectation f - c| :=
    ex_le_ex_add fun a _ => (abs_sub_le _ c _).trans_eq (by rw [abs_sub_comm c])
  linarith [hf.abs_ex_sub_le c]

/-- Averaging: some value in the support is at least the mean. -/
theorem HasEx.exists_ex_le (hf : μ.HasEx f := by bdd) : ∃ a ∈ μ.support, μ.expectation f ≤ f a := by
  by_contra! h
  obtain ⟨a, ha⟩ := μ.support_nonempty
  have lt : μ.expectation f < μ.expectation fun _ => μ.expectation f :=
    hf.tsum_lt_tsum (real_mul_le fun b hb => (h b hb).le) (mul_lt_mul_of_pos_left (h a ha) (real_pos ha)) (const _)
  simp at lt

/-- A mean of values of a continuous function on an interval is a value. -/
theorem exists_eq_ex (μ : PMF α) {S : Set ℝ} (hS : IsPreconnected S) {p : ℝ → ℝ}
    (hp : ContinuousOn p S) (mem : ∀ t, p t ∈ Set.Icc 0 1) {ρ : α → ℝ} (hρ : ∀ a, ρ a ∈ S) :
    ∃ t ∈ S, p t = μ.expectation fun a => p (ρ a) := by
  have summable : μ.HasEx fun a => p (ρ a) := .comp (.of_mem_Icc mem) ρ
  obtain ⟨high, -, upper⟩ := summable.exists_ex_le
  obtain ⟨low, -, lower⟩ := summable.neg.exists_ex_le
  rw [ex_neg, neg_le_neg_iff] at lower
  exact hS.intermediate_value (hρ low) (hρ high) hp ⟨lower, upper⟩

end PMF
