/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Inequalities

/-! # Covariances, and bounds for the covariance with a function that has values in `[0, 1]` -/

public section

namespace PMF

variable {α : Type*} {μ : PMF α} {Φ f : α → ℝ} {C : ℝ}

/-- The covariance `E (g f) - E g · E f`. -/
@[expose] noncomputable def cov (μ : PMF α) (g f : α → ℝ) : ℝ :=
  (μ.expectation fun x => g x * f x) - μ.expectation g * μ.expectation f

private theorem ex_sub_mul_sub (hΦ : Bdd Φ) (hf : μ.HasEx f) (a m : ℝ) :
    (μ.expectation fun x => (Φ x - a) * (f x - m)) = μ.cov Φ f + (μ.expectation Φ - a) * (μ.expectation f - m) := by
  simp only [cov, mul_sub, sub_mul]
  rw [HasEx.ex_sub, HasEx.ex_sub (.bdd_mul hΦ hf), HasEx.ex_sub, ex_const_mul, ex_mul_const, ex_const]
  ring

/-- If one factor is centered, the other one may be shifted. -/
theorem cov_eq_left (hΦ : Bdd Φ) (hf : μ.HasEx f) (m : ℝ) :
    μ.cov Φ f = μ.expectation fun x => (Φ x - μ.expectation Φ) * (f x - m) := by
  simp [ex_sub_mul_sub hΦ hf]

@[inherit_doc cov_eq_left]
theorem cov_eq_right (hΦ : Bdd Φ) (hf : μ.HasEx f) (a : ℝ) :
    μ.cov Φ f = μ.expectation fun x => (Φ x - a) * (f x - μ.expectation f) := by
  simp [ex_sub_mul_sub hΦ hf]

variable (h01 : ∀ x, Φ x ∈ Set.Icc 0 1)
include h01

/-- The covariance with a function with values in `[0, 1]` is at most the mean distance from any number. -/
theorem abs_cov_le_ex_abs (hf : μ.HasEx f) (m : ℝ) :
    |μ.cov Φ f| ≤ μ.expectation fun x => |f x - m| := by
  have mean := μ.ex_mem_Icc h01
  rw [cov_eq_left (.of_mem_Icc h01) hf m]
  exact abs_ex_le_ex fun x _ => (abs_mul ..).trans_le
    (mul_le_of_le_one_left (abs_nonneg _) (abs_sub_le_of_nonneg_of_le (h01 x).1 (h01 x).2 mean.1 mean.2))

/-- … and at most half the mean distance from the mean. -/
theorem abs_cov_le_half_ex_abs (hf : μ.HasEx f) :
    |μ.cov Φ f| ≤ (μ.expectation fun x => |f x - μ.expectation f|) / 2 := by
  rw [cov_eq_right (.of_mem_Icc h01) hf (1 / 2), ← ex_div_const]
  refine abs_ex_le_ex fun x _ => (abs_mul ..).trans_le ?_
  have : |Φ x - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [(h01 x).1], by linarith [(h01 x).2]⟩
  nlinarith [abs_nonneg (f x - μ.expectation f)]

/-- The covariance with a function with values in `[0, 1]` is at most half the standard deviation (Cauchy-Schwarz). -/
theorem abs_cov_le_half {m : ℝ} (hC : 0 ≤ C) (hf : μ.HasEx fun x => (f x - m) ^ 2)
    (le : (μ.expectation fun x => (f x - m) ^ 2) ≤ C ^ 2) : |μ.cov Φ f| ≤ C / 2 := by
  have bounded : Bdd Φ := .of_mem_Icc h01
  have first : μ.HasEx f := by simpa using hf.of_sq.add (.const m)
  have has_var : μ.HasEx fun x => (Φ x - μ.expectation Φ) ^ 2 := by bdd
  have var : (μ.expectation fun x => (Φ x - μ.expectation Φ) ^ 2) ≤ 1 / 4 :=
    calc _ ≤ (1 - 2 * μ.expectation Φ) * μ.expectation Φ + μ.expectation Φ ^ 2 :=
      ex_le_affine fun x _ => by nlinarith [(h01 x).1, (h01 x).2]
      _ ≤ 1 / 4 := by nlinarith [sq_nonneg (μ.expectation Φ - 1 / 2)]
  rw [cov_eq_left bounded first m]
  refine abs_le_of_sq_le_sq' ((ex_mul_sq_le has_var hf).trans ?_) (by positivity) |> abs_le.2
  grw [var, le]
  exacts [le_of_eq (by ring), μ.ex_nonneg fun _ => sq_nonneg _]

end PMF
