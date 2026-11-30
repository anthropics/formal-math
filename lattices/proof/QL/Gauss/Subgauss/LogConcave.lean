/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Subgauss.Basic
public import Mathlib.Analysis.Convex.Strong
import QL.Analysis.Measure.Prekopa

/-! # Strongly log-concave vectors are subgaussian -/

public section

namespace QL

open Real MeasureTheory
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f : V → ℝ} {α : ℝ}

/-- The hypothesis of the Prékopa–Leindler inequality at the midpoint, for `f` tilted by `exp ⟪u, ·⟫` and by
`exp (-⟪u, ·⟫)`, in logarithms. -/
private theorem log_tilted_le (hα : 0 < α) (convex : StrongConvexOn Set.univ α fun x => -log (f x)) (u x y : V) :
    (log (f x) + ⟪u, x⟫_ℝ) * (1 / 2) + (log (f y) + ⟪u, -y⟫_ℝ) * (1 / 2) ≤
      ‖u‖ ^ 2 / (2 * α) + log (f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) := by
  have midpoint := convex.2 (Set.mem_univ x) (Set.mem_univ y) one_half_pos.le one_half_pos.le (add_halves 1)
  have schwarz : ⟪u, x⟫_ℝ + ⟪u, -y⟫_ℝ ≤ ‖u‖ * ‖x - y‖ := by
    rw [← inner_add_right, ← sub_eq_add_neg]
    exact real_inner_le_norm ..
  have amgm : ‖u‖ * ‖x - y‖ ≤ ‖u‖ ^ 2 / α + α / 4 * ‖x - y‖ ^ 2 := by
    field_simp
    linarith [sq_nonneg (2 * ‖u‖ - α * ‖x - y‖)]
  simp only [smul_eq_mul] at midpoint
  rw [mul_comm 2 α, ← div_div]
  linarith

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- [LRR26, Lemma 2.1 (iii)] for an even density: `E exp ⟪u, X⟫ ≤ exp(‖u‖² / (2α))`. The source cites the criterion
of Bakry and Émery; here it follows from the Prékopa–Leindler inequality. -/
theorem subgauss_of_strongConvexOn (hf : Measurable f) (pos : ∀ x, 0 < f x) (even : ∀ x, f (-x) = f x)
    (total : ∫⁻ x, ENNReal.ofReal (f x) = 1) (hα : 0 < α) (convex : StrongConvexOn Set.univ α fun x => -log (f x)) :
    Subgauss (volume.withDensity fun x => ENNReal.ofReal (f x)) id √(2 * π / α) := fun a => by
  set u := (2 * π) • a
  let tilted (x : V) := ENNReal.ofReal (exp (log (f x) + ⟪u, x⟫_ℝ))
  have moment : ∫⁻ x, ENNReal.ofReal (exp (2 * π * ⟪a, id x⟫_ℝ)) ∂volume.withDensity (fun x => .ofReal (f x)) =
      ∫⁻ x, tilted x := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hf.ennreal_ofReal (by fun_prop)]
    refine lintegral_congr fun x => ?_
    simp only [tilted, u, exp_add, exp_log (pos x), ENNReal.ofReal_mul (pos x).le, real_inner_smul_left, Pi.mul_apply,
      id]
  have exponent : π * √(2 * π / α) ^ 2 * ‖a‖ ^ 2 = ‖u‖ ^ 2 / (2 * α) := by
    rw [sq_sqrt (by positivity), norm_smul, mul_pow, norm_of_nonneg two_pi_pos.le]
    field
  have inequality : (∫⁻ x, tilted x) ^ (1 / 2 : ℝ) * (∫⁻ y, tilted (-y)) ^ (1 / 2 : ℝ) ≤
      ∫⁻ z, ENNReal.ofReal (exp (‖u‖ ^ 2 / (2 * α))) * ENNReal.ofReal (f z) := by
    refine prekopa_leindler (by fun_prop) one_half_pos one_half_pos (add_halves 1) fun x y => ?_
    simp only [tilted, even, ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, ← ENNReal.ofReal_mul (exp_pos _).le,
      ← exp_add]
    rw [← exp_log (pos (_ + _)), ← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (log_tilted_le hα convex u x y))
  rwa [lintegral_neg_eq_self, ← ENNReal.rpow_add_of_nonneg _ _ one_half_pos.le one_half_pos.le, add_halves,
    ENNReal.rpow_one, lintegral_const_mul _ hf.ennreal_ofReal, total, mul_one, ← moment, ← exponent] at inequality

end QL
