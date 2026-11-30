/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Line
import QL.Analysis.Measure.Inequalities
import QL.Analysis.Measure.Prekopa
import QL.LinAlg.Euclid.ProjAlong
import QL.Num.Logs.Basic
public import QL.LinAlg.Euclid.Norm

/-! # The Prékopa–Leindler inequality for Gaussian measures -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Real Set Module
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {s : ℝ}

theorem prekopa_leindler_gauss (hs : 0 < s) {f g h : E → ℝ≥0∞} (hh : Measurable h) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1)
    (H : ∀ x y, f x ^ a * g y ^ b ≤ .ofReal (exp (π * (a * b) * ‖x - y‖ ^ 2 / s ^ 2)) * h (a • x + b • y)) :
    (∫⁻ x, f x ∂gaussianMeasure E s) ^ a * (∫⁻ x, g x ∂gaussianMeasure E s) ^ b ≤ ∫⁻ x, h x ∂gaussianMeasure E s := by
  simp only [lintegral_gaussianMeasure hs]
  have hr : Measurable fun x : E => ENNReal.ofReal (gaussianWeight s x / s ^ finrank ℝ E) := by fun_prop
  refine prekopa_leindler (hr.fun_mul hh).aemeasurable ha hb hab fun x y => ?_
  have pos (z : E) : 0 < gaussianWeight s z / s ^ finrank ℝ E := div_pos (gaussianWeight_pos ..) (by positivity)
  have dens : (gaussianWeight s x / s ^ finrank ℝ E) ^ a * (gaussianWeight s y / s ^ finrank ℝ E) ^ b *
      exp (π * (a * b) * ‖x - y‖ ^ 2 / s ^ 2) =
      gaussianWeight s (a • x + b • y) / s ^ finrank ℝ E := by
    rw [gaussianWeight, gaussianWeight, gaussianWeight, norm_sq_combo x y hab]
    logs
  rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le, mul_mul_mul_comm, ← dens,
    ENNReal.ofReal_mul (by have := pos x; have := pos y; positivity), ENNReal.ofReal_mul (by have := pos x; positivity),
    ENNReal.ofReal_rpow_of_pos (pos x), ENNReal.ofReal_rpow_of_pos (pos y), mul_assoc _ _ (h _)]
  exact mul_le_mul_right (H x y) _

/-- The Prékopa–Leindler inequality for `f`, the exponential of a centered variable, and a constant. -/
theorem lintegral_le_of_centered {f : E → ℝ≥0∞} {F : E → ℝ} (int : Integrable F (stdGaussian E)) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) {C : ℝ≥0∞}
    (H : ∀ x y, f x ^ a * .ofReal (exp (c * (F y - ∫ z, F z ∂stdGaussian E))) ^ b ≤
      .ofReal (exp (a * b * ‖x - y‖ ^ 2 / 2)) * C ^ a) : ∫⁻ x, f x ∂stdGaussian E ≤ C := by
  have pl := prekopa_leindler_gauss (sqrt_pos.2 two_pi_pos) measurable_const ha hb hab fun x y =>
    (H x y).trans_eq (by rw [sq_sqrt two_pi_pos.le]; congr 3; field)
  have centered := one_le_lintegral_exp ((int.sub (integrable_const (∫ z, F z ∂stdGaussian E))).const_mul c)
    (by simp [integral_const_mul, integral_sub int])
  rw [gaussianMeasure_sqrt_two_pi, lintegral_const, measure_univ, mul_one] at pl
  exact (ENNReal.rpow_le_rpow_iff ha).1 ((le_mul_of_one_le_right' (ENNReal.one_le_rpow centered hb)).trans pl)

end QL
