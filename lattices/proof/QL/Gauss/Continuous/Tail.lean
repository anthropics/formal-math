/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Moments
public import QL.Gauss.Weight.TailFn

/-! # The tails of the norm of a continuous Gaussian -/

public section

namespace QL

open Module Real MeasureTheory ProbabilityTheory

variable {s t : ℝ} {n : ℕ}
  {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

/-- P02 Fact 2.3 (b), continuous; P03 Fact 1.5 (b). -/
theorem gaussianMeasure_tail (hs : 0 < s) (hr : finrank ℝ F ≤ n)
    (ht : (√(2 * π))⁻¹ ≤ t) : (gaussianMeasure F s).real {x | t * √n * s ≤ ‖x‖} ≤ tailFn t ^ n := by
  have ha := one_le_mul_sqrt ht
  have hs' : 0 < t * √(2 * π) * s := by positivity
  have hB : MeasurableSet {x : F | t * √n * s ≤ ‖x‖} := measurableSet_le measurable_const measurable_norm
  rw [gaussianMeasure_real_apply hs hB, integral_div, ← integral_indicator hB, div_le_iff₀ (by positivity)]
  refine (integral_mono ((integrable_gaussianWeight hs).indicator hB) ((integrable_gaussianWeight hs').const_mul _)
    (indicator_gaussianWeight_le hs ht)).trans ?_
  rw [integral_const_mul, integral_gaussianWeight hs', tailFn_eq, mul_pow, mul_pow _ (exp _), ← mul_assoc,
    mul_comm (exp _ ^ n)]
  gcongr

/-- The tail bound at `t = 1`, continuous, for any base `a ≥ 0.18`. -/
theorem gaussianMeasure_tail_one (hs : 0 < s) (hr : finrank ℝ F ≤ n) {a : ℝ} (ha : 0.18 ≤ a := by norm_num) :
    (gaussianMeasure F s).real {x | √n * s ≤ ‖x‖} ≤ a ^ n := by
  simpa only [one_mul] using
    (gaussianMeasure_tail hs hr inv_sqrt_two_pi_le_one).trans (tailFn_one_pow_le n (by linarith))

/-- Chernoff's bound for short vectors, from the mean of `exp (-a ‖x‖²)` with `a = π y / (s² (1 - y))`. -/
theorem gaussianMeasure_short_tail (hs : 0 < s) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    (gaussianMeasure F s).real {x | ‖x‖ ^ 2 ≤ (1 - y) * finrank ℝ F * (s ^ 2 / (2 * π))} ≤
      √((1 - y) * exp y) ^ finrank ℝ F := by
  have hy := sub_pos.2 h1
  set a := π * y / (s ^ 2 * (1 - y))
  have nonpos : -a ≤ 0 := neg_nonpos.2 (by positivity)
  have ratio : 1 - -a * s ^ 2 / π = (1 - y)⁻¹ := by
    unfold a
    field
  obtain ⟨int, moment⟩ := integral_exp_norm_sq_gaussianMeasure (F := F) hs
    ((mul_nonpos_of_nonpos_of_nonneg nonpos (sq_nonneg s)).trans_lt pi_pos)
  refine (measure_le_le_exp_mul_mgf (X := fun x : F => ‖x‖ ^ 2) _ nonpos int).trans_eq ?_
  rw [mgf, moment, ratio, sqrt_inv, inv_inv, sqrt_mul hy.le, ← exp_half, mul_pow, ← exp_nat_mul, mul_comm]
  congr 2
  unfold a
  field_simp

end QL
