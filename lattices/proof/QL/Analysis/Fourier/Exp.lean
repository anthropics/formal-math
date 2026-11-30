/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import QL.Num.Rat.Denominator
import QL.Algebra.Circle.Torsion
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Uniform

/-! # The character `e(t)` of the real line; geometric sums -/

public section

namespace QL

section
open MeasureTheory Polynomial Real
open scoped Nat RealInnerProductSpace

/-- `e(t) = exp(2 π i t)` -/
@[expose] noncomputable def ee : AddChar ℝ ℂ := Circle.coeHom.compAddChar Real.fourierChar

end

open Complex Finset
open scoped Real FourierTransform

theorem ee_eq_exp (t : ℝ) : ee t = exp (2 * π * I * t) := by
  rw [mul_right_comm]
  exact_mod_cast Real.fourierChar_apply t

theorem ee_eq_toCircle (t : ℝ) : ee t = AddCircle.toCircle (t : UnitAddCircle) := by
  simp [ee_eq_exp, AddCircle.toCircle_apply_mk, mul_right_comm]

@[simp] theorem norm_ee (t : ℝ) : ‖ee t‖ = 1 := Circle.norm_coe _

theorem ee_eq_one_iff {t : ℝ} : ee t = 1 ↔ ∃ n : ℤ, t = n := by
  rw [ee_eq_toCircle, Circle.coe_eq_one, ← coe_unitAddCircle_eq_zero]
  exact (AddCircle.injective_toCircle one_ne_zero).eq_iff' AddCircle.toCircle_zero

@[simp] theorem ee_intCast (n : ℤ) : ee n = 1 := ee_eq_one_iff.2 ⟨n, rfl⟩

theorem ee_re (t : ℝ) : (ee t).re = Real.cos (2 * π * t) := exp_ofReal_mul_I_re _

theorem ee_im (t : ℝ) : (ee t).im = Real.sin (2 * π * t) := exp_ofReal_mul_I_im _

theorem conj_ee (t : ℝ) : starRingEnd ℂ (ee t) = ee (-t) := by simp [ee_eq_exp, ← exp_conj, map_ofNat]

/-- The geometric sum, with the denominator cleared. -/
theorem sum_ee_mul_sin (l : ℕ) (t : ℝ) :
    (∑ j ∈ range l, ee (j * t)) * Real.sin (π * t) = ee ((l - 1) * t / 2) * Real.sin (π * (l * t)) := by
  have cos_sum := Real.sin_mul_sum_cos l (2 * (π * t)) 0
  have sin_sum := Real.sin_mul_sum_sin l (2 * (π * t)) 0
  apply Complex.ext <;> simp only [re_mul_ofReal, im_mul_ofReal, re_sum, im_sum, ee_re, ee_im]
  · convert (mul_comm ..).trans (cos_sum.trans (mul_comm ..)) using 4 <;> ring_nf
  · convert (mul_comm ..).trans (sin_sum.trans (mul_comm ..)) using 4 <;> ring_nf

theorem norm_sum_ee_mul (l : ℕ) (t : ℝ) :
    ‖∑ j ∈ range l, ee (j * t)‖ * |Real.sin (π * t)| = |Real.sin (π * (l * t))| := by
  simpa [-ofReal_sin] using congrArg norm (sum_ee_mul_sin l t)

end QL
