/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import QL.Num.Logs.Basic
import QL.Gauss.Continuous.Std
public import PaperDetails.Common.GaussianMeasure

/-! # Standard Gaussian vectors: the mean of the norm -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Real Set Module
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- `∫₀^∞ y^k exp(-y²/2) dy` -/
private noncomputable def mom (k : ℕ) : ℝ := ∫ y in Ioi (0 : ℝ), y ^ k * exp (-y ^ 2 / 2)

private theorem mom_eq (k : ℕ) : mom k = (1 / 2 : ℝ) ^ (-(k + 1 : ℝ) / 2) * (1 / 2) * Gamma ((k + 1) / 2) := by
  rw [← integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith [k.cast_nonneg (α := ℝ)]) one_half_pos, mom]
  simp only [rpow_natCast, rpow_two]
  congr! 4
  ring

@[sign] private theorem mom_pos (k : ℕ) : 0 < mom k := by rw [mom_eq]; positivity

private theorem mom_add_two (k : ℕ) : mom (k + 2) = (k + 1) * mom k := by
  rw [mom_eq, mom_eq, show (((k + 2 : ℕ) : ℝ) + 1) / 2 = (k + 1) / 2 + 1 by push_cast; ring,
    Gamma_add_one (by positivity), show -(((k + 2 : ℕ) : ℝ) + 1) / 2 = -(k + 1) / 2 - 1 by push_cast; ring,
    rpow_sub_one (by norm_num)]
  ring

private theorem integral_norm_eq {k : ℕ} (hk : finrank ℝ E = k + 1) :
    ∫ x, ‖x‖ ∂stdGaussian E = mom (k + 1) / mom k := by
  have : Nontrivial E := Module.nontrivial_of_finrank_eq_succ hk
  obtain ⟨c, density⟩ : ∃ c, ∀ f : E → ℝ, ∫ x, f x ∂stdGaussian E = ∫ x, f x * (c * exp (-‖x‖ ^ 2 / 2)) := by
    refine ⟨(√(2 * π) ^ finrank ℝ E)⁻¹, fun f => ?_⟩
    rw [← gaussianMeasure_sqrt_two_pi, integral_gaussianMeasure (by positivity)]
    congr with x
    rw [gaussianWeight_sqrt_two_pi, smul_eq_mul]
    ring
  have mass := (density fun _ => 1).trans (integral_fun_norm_addHaar volume fun y => 1 * (c * exp (-y ^ 2 / 2)))
  have mean := (density fun x => ‖x‖).trans (integral_fun_norm_addHaar volume fun y => y * (c * exp (-y ^ 2 / 2)))
  simp only [hk, Nat.add_sub_cancel, smul_eq_mul, one_mul, mul_left_comm _ c, ← mul_assoc, ← pow_succ,
    integral_const, probReal_univ, nsmul_eq_mul] at mass mean
  simp only [mul_assoc c, integral_const_mul] at mass mean
  rw [eq_div_iff (mom_pos k).ne', mean, mom, mom]
  linear_combination (-∫ y in Ioi (0 : ℝ), y ^ (k + 1) * exp (-y ^ 2 / 2)) * mass

/-- The number `E ‖g‖` in dimension `k + 1`. -/
private noncomputable def mean (k : ℕ) : ℝ := mom (k + 1) / mom k

private theorem mean_pos (k : ℕ) : 0 < mean k := div_pos (mom_pos _) (mom_pos _)

private theorem mean_mul (k : ℕ) : mean k * mean (k + 1) = k + 1 := by
  rw [mean, mean, mom_add_two]
  field_simp

private theorem mean_add_two (k : ℕ) : mean (k + 2) = (k + 2) / (k + 1) * mean k := by
  refine mul_left_cancel₀ (mean_pos (k + 1)).ne' ?_
  rw [mean_mul (k + 1), mul_left_comm, mul_comm (mean _), mean_mul k]
  push_cast
  field

private theorem mean_sq_le (k : ℕ) : mean k ^ 2 ≤ k + 1 := by
  have le := integral_norm_stdGaussian_le (E := EuclideanSpace ℝ (Fin (k + 1)))
  rw [integral_norm_eq finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, Nat.cast_succ] at le
  exact (le_sqrt (mean_pos k).le (by positivity)).1 le

/-- `(E ‖g‖)² ≤ n - 1/2 + 0.15/n`: the quotient of the two sides increases along `n, n + 2, …` to a limit at most 1. -/
private theorem mean_sq_le_sharp (k : ℕ) : mean k ^ 2 ≤ k + 1 / 2 + 0.15 / (k + 1) := by
  let u (k : ℕ) : ℝ := k + 1 / 2 + 0.15 / (k + 1)
  have le_u (k) : k + 1 / 2 ≤ u k := le_add_of_nonneg_right (by positivity)
  have u_pos (k) : 0 < u k := lt_of_lt_of_le (by positivity) (le_u k)
  have step (k) : mean k ^ 2 / u k ≤ mean (k + 2) ^ 2 / u (k + 2) := by
    have hk := k.cast_nonneg (α := ℝ)
    have ratio : 1 / u k ≤ ((k + 2) / (k + 1)) ^ 2 / u (k + 2) := by
      rw [div_le_div_iff₀ (u_pos k) (u_pos (k + 2))]
      simp only [u]
      push_cast
      field_simp
      nlinarith [sq_nonneg (k - 1 : ℝ), pow_nonneg hk 3]
    rw [mean_add_two, mul_pow, mul_div_right_comm, div_eq_inv_mul, inv_eq_one_div]
    gcongr
  have steps (j : ℕ) : mean k ^ 2 / u k ≤ mean (k + 2 * j) ^ 2 / u (k + 2 * j) := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact ih.trans (step _)
  have near_one (j : ℕ) : mean k ^ 2 / u k ≤ 1 + 1 / (j + 1 : ℝ) :=
    calc mean k ^ 2 / u k ≤ mean (k + 2 * j) ^ 2 / u (k + 2 * j) := steps j
      _ ≤ ((k + 2 * j : ℕ) + 1) / ((k + 2 * j : ℕ) + 1 / 2) := by
          gcongr
          exacts [mean_sq_le _, le_u _]
      _ ≤ 1 + 1 / (j + 1 : ℝ) := by logs
  have limit := ge_of_tendsto' ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1) near_one
  rwa [add_zero, div_le_one (u_pos k)] at limit

private theorem mean_step (k : ℕ) : √(k + 1 + 1) - mean (k + 1) ≤ √(k + 1) - mean k := by
  have hk := k.cast_nonneg (α := ℝ)
  set x := √(k + 1 : ℝ)
  set y := √(k + 1 + 1 : ℝ)
  set c := 0.15 / (k + 1 : ℝ)
  have x_sq : x ^ 2 = k + 1 := sq_sqrt (by positivity)
  have y_sq : y ^ 2 = k + 1 + 1 := sq_sqrt (by positivity)
  have le_mul : k + 1 + 1 / 3 ≤ x * y := by
    rw [← sqrt_mul (by positivity)]
    exact le_sqrt_of_sq_le (by linarith)
  have c_le : c ≤ 0.15 := div_le_self (by norm_num) (by linarith)
  have c_mul : c * (k + 1) = 0.15 := div_mul_cancel₀ _ (by positivity)
  have sharp : mean k ^ 2 ≤ k + 1 / 2 + c := mean_sq_le_sharp k
  have mean_le : mean k ≤ (1 / 2 - c) * (x + y) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) (by positivity))
    calc mean k ^ 2 ≤ k + 1 / 2 + c := sharp
      _ ≤ (1 / 2 - c) ^ 2 * (4 * k + 17 / 3) := by nlinarith [mul_nonneg hk (sq_nonneg c)]
      _ ≤ (1 / 2 - c) ^ 2 * (x + y) ^ 2 := by gcongr; linarith
      _ = _ := (mul_pow ..).symm
  have gap_le : mean k * (y - x) ≤ 1 / 2 - c := by
    refine le_of_mul_le_mul_right (le_of_eq_of_le ?_ mean_le) (by positivity)
    linear_combination mean k * (y_sq - x_sq)
  refine le_of_mul_le_mul_left ?_ (mean_pos k)
  linarith [mean_mul k]

/-- The difference `√n - E ‖g‖` decreases with the dimension `n ≥ 1`. -/
theorem sqrt_sub_integral_norm_anti {E' : Type} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] (h₁ : 1 ≤ finrank ℝ E)
    (h : finrank ℝ E ≤ finrank ℝ E') :
    √(finrank ℝ E') - ∫ x, ‖x‖ ∂stdGaussian E' ≤ √(finrank ℝ E) - ∫ x, ‖x‖ ∂stdGaussian E := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h₁
  obtain ⟨k', hk'⟩ := Nat.exists_eq_add_of_le' (h₁.trans h)
  rw [integral_norm_eq hk, integral_norm_eq hk', hk, hk']
  push_cast
  exact antitone_nat_of_succ_le (f := fun k => √(k + 1) - mean k) (fun k => by simpa using mean_step k) (by omega)

end QL
