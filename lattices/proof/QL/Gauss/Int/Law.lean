/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Int.Basic
public import QL.Prob.Laws.Avg

/-! # The discrete Gaussian on `ℤ` -/

public section

namespace QL

open Real

variable {s : ℝ}

@[simp] theorem integerGaussianAt_zero (s : ℝ) : integerGaussianAt s 0 = integerGaussian s := by
  simp only [integerGaussianAt, integerGaussian, sub_zero]

theorem integerGaussianAt_eq (hs : 0 < s) (c : ℝ) :
    integerGaussianAt s c = gaussianLaw fun z : ℤ => (z - c) ^ 2 / s ^ 2 :=
  PMF.ext_real fun z => (PMF.real_weighted_ofReal (fun _ => (exp_pos _).le) (gaussSummable_int hs c)
    (intMass_pos hs c) z).trans (gaussianLaw_real (gaussSummable_int hs c) z).symm

theorem integerGaussianAt_real (hs : 0 < s) (c : ℝ) (z : ℤ) :
    (integerGaussianAt s c).real z = exp (-π * ((z - c) ^ 2 / s ^ 2)) / intMass s c :=
  integerGaussianAt_eq hs c ▸ gaussianLaw_real (gaussSummable_int hs c) z

theorem integerGaussian_real (hs : 0 < s) (z : ℤ) :
    (integerGaussian s).real z = exp (-π * (z ^ 2 / s ^ 2)) / intMass s 0 := by
  rw [← integerGaussianAt_zero, integerGaussianAt_real hs, sub_zero]

theorem integerGaussianAt_add_int (hs : 0 < s) (c : ℝ) (z : ℤ) :
    integerGaussianAt s (c + z) = (integerGaussianAt s c).map (· + z) := by
  rw [integerGaussianAt_eq hs, integerGaussianAt_eq hs, ← gaussianLaw_map_equiv (.addRight z) (gaussSummable_int hs _)]
  simp

/-- The exponential moments, by completing the square. -/
theorem hasSum_integerGaussianAt_exp (hs : 0 < s) (c t : ℝ) :
    HasSum (fun z : ℤ => (integerGaussianAt s c).real z * exp (2 * π * t * (z - c) / s))
    (exp (π * t ^ 2) * intMass s (c + t * s) / intMass s c) := by
  rw [integerGaussianAt_eq hs, mul_div_assoc]
  refine ((hasSum_gaussianLaw_mul_exp (gaussSummable_int hs c) (gaussSummable_int hs (c + t * s))).mul_left
    _).congr_fun fun z => ?_
  rw [mul_left_comm, ← exp_add]
  congr 2
  field

theorem meas_integerGaussianAt (s : ℝ) : PMF.Meas (integerGaussianAt s) := .weighted (fun _ => by fun_prop) 0

@[fun_prop] theorem measurable_integerGaussianAt (s : ℝ) : Measurable fun c => (integerGaussianAt s c).toMeasure :=
  (meas_integerGaussianAt s).toMeasure

end QL
