/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Sum.Basic
public import QL.Prob.Distance.NearConst

/-! # What the Poisson summation formula gives for the masses of cosets

The mass `m c` of a coset is the volume factor `D` times a series over the dual points `w`. The term of `w = 0` is
`1`, and the other terms are bounded by the dual weights. -/

public section

namespace QL

open Real

variable {W C : Type*} [Zero W] [Zero C] {m : C → ℝ} {D ε : ℝ} {q : W → ℝ} {θ : W → C → ℝ}

/-- The Poisson summation formula for the masses `m c`, with the dual exponents `q w` and the pairing `θ`. -/
structure PoissonSum (m : C → ℝ) (D : ℝ) (q : W → ℝ) (θ : W → C → ℝ) : Prop where
  pos : 0 < D
  summable : GaussSummable q
  zero : q 0 = 0
  zero_left (c) : θ 0 c = 0
  zero_right (w) : θ w 0 = 0
  eq_cos (c) : m c = D * ∑' w, exp (-π * q w) * cos (2 * π * θ w c)

omit [Zero W] [Zero C] in
/-- The real part of the formula. -/
theorem GaussSummable.eq_cos (h : GaussSummable q) {m : ℝ} {θ : W → ℝ}
    (e : (m : ℂ) = D * ∑' w, (exp (-π * q w) : ℂ) * Complex.exp (2 * π * Complex.I * θ w)) :
    m = D * ∑' w, exp (-π * q w) * cos (2 * π * θ w) := by
  have phase (w) : (2 * π * Complex.I * θ w : ℂ) = (2 * π * θ w : ℝ) * Complex.I := by push_cast; ring
  have real := congrArg Complex.re e
  rw [Complex.ofReal_re, Complex.re_ofReal_mul, Complex.re_tsum (h.of_norm_bounded fun w => by
    rw [phase, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (exp_pos _).le])] at real
  simpa only [phase, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] using real

namespace PoissonSum

variable (h : PoissonSum m D q θ)
include h

theorem one_le : 1 ≤ gaussianSum q := one_le_gaussianSum h.summable h.zero

/-- The formula without a shift. -/
theorem eq_dual : m 0 = D * gaussianSum q := by simp [h.eq_cos, h.zero_right, gaussianSum]

theorem le_mass : D ≤ m 0 := h.eq_dual ▸ le_mul_of_one_le_right h.pos.le h.one_le

/-- The terms of the nonzero dual points are the error. -/
theorem abs_sub_le (c : C) : |m c - D| ≤ D * (gaussianSum q - 1) := by
  classical
  have term_le (w) : ‖exp (-π * q w) * cos (2 * π * θ w c)‖ ≤ exp (-π * q w) := by
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (exp_pos _).le (abs_cos_le_one _)
  have rest := (hasSum_ite_sub_hasSum (h.summable.of_norm_bounded term_le).hasSum 0).norm_le_of_bounded
    (hasSum_ite_sub_hasSum h.summable.hasSum 0) fun w => by
      split_ifs
      exacts [norm_zero.le, term_le w]
  rw [h.eq_cos, ← mul_sub_one, abs_mul, abs_of_pos h.pos]
  exact mul_le_mul_of_nonneg_left (by simpa [h.zero, h.zero_left, gaussianSum] using rest) h.pos.le

theorem le_zero (c : C) : m c ≤ m 0 := by linarith [h.eq_dual, (abs_le.1 (h.abs_sub_le c)).2]

variable (le : gaussianSum q - 1 ≤ ε)
include le

theorem mem_Icc (c : C) : m c ∈ Set.Icc ((1 - ε) * D) ((1 + ε) * D) := by
  obtain ⟨lower, upper⟩ := abs_le.1 ((h.abs_sub_le c).trans (mul_le_mul_of_nonneg_left le h.pos.le))
  constructor <;> linarith

theorem exists_eq (c : C) : ∃ ϑ, |ϑ| ≤ ε ∧ m c = (1 + ϑ) * D := by
  refine ⟨(m c - D) / D, ?_, by field [h.pos.ne']⟩
  rw [abs_div, abs_of_pos h.pos, div_le_iff₀' h.pos]
  exact (h.abs_sub_le c).trans (mul_le_mul_of_nonneg_left le h.pos.le)

theorem nearConst : NearConst ε m := ⟨D, h.pos, h.mem_Icc le⟩

end PoissonSum

end QL
