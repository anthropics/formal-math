/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import QL.Num.Special.Exp

/-! # The Laplace transform method: a tail bound from bounds for the even moments -/

public section

namespace QL

open MeasureTheory Real
open scoped Nat

/-- The variables `T p` dominate `2 t^(2p)` on `S`, and their means grow as the moments of a Gaussian variable. -/
theorem measureReal_le_of_even_moments {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {T : ℕ → Ω → ℝ}
    (hi : ∀ p, Integrable (T p) μ) (h0 : ∀ p ω, 0 ≤ T p ω) {d v t : ℝ} (hd : 0 ≤ d) (hv : 0 < v) (ht : 0 ≤ t)
    (hm : ∀ p, (∫ ω, T p ω ∂μ) / (2 * p)! ≤ d * ((v / 2) ^ p / p !)) {S : Set Ω}
    (hS : ∀ ω ∈ S, ∀ p, 2 * t ^ (2 * p) ≤ T p ω) : μ.real S ≤ d * exp (-t ^ 2 / (2 * v)) := by
  set θ := t / v with hθ
  have θ_nonneg : 0 ≤ θ := by positivity
  have coeff_nonneg (p : ℕ) : 0 ≤ θ ^ (2 * p) / (2 * p)! := by positivity
  have large : S ⊆ {ω | .ofReal (exp (θ * t)) ≤ ∑' p, ENNReal.ofReal (θ ^ (2 * p) / (2 * p)! * T p ω)} := fun ω hω => by
    have series := (Real.hasSum_cosh (θ * t)).mul_left 2
    calc ENNReal.ofReal (exp (θ * t)) ≤ .ofReal (2 * cosh (θ * t)) :=
          ENNReal.ofReal_le_ofReal (by rw [cosh_eq]; linarith [exp_pos (-(θ * t))])
      _ ≤ _ := by
        rw [← series.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) series.summable]
        exact ENNReal.tsum_le_tsum fun p => ENNReal.ofReal_le_ofReal
          (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left (hS ω hω p) (coeff_nonneg p)))
  have meas (p : ℕ) : AEMeasurable (fun ω => ENNReal.ofReal (θ ^ (2 * p) / (2 * p)! * T p ω)) μ :=
    ((hi p).const_mul _).aemeasurable.ennreal_ofReal
  have mean_le : ∫⁻ ω, ∑' p, ENNReal.ofReal (θ ^ (2 * p) / (2 * p)! * T p ω) ∂μ ≤
      .ofReal (d * exp (θ ^ 2 * (v / 2))) := by
    have series := (hasSum_pow_div_factorial (θ ^ 2 * (v / 2))).mul_left d
    rw [lintegral_tsum meas, ← series.tsum_eq,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) series.summable]
    refine ENNReal.tsum_le_tsum fun p => ?_
    rw [← ofReal_integral_eq_lintegral_ofReal ((hi p).const_mul _)
      (ae_of_all _ fun ω => mul_nonneg (coeff_nonneg p) (h0 p ω)), integral_const_mul]
    refine ENNReal.ofReal_le_ofReal
      (le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left (hm p) (pow_nonneg θ_nonneg (2 * p))).trans_eq ?_))
    rw [mul_pow, pow_mul]; ring
  have markov :=
    ((measure_mono large).trans (meas_ge_le_lintegral_div (AEMeasurable.tsum meas) (by simp [exp_pos]) (by simp))).trans
    (ENNReal.div_le_div_right mean_le _)
  rw [← ENNReal.ofReal_div_of_pos (exp_pos _), mul_div_assoc, ← exp_sub] at markov
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (markov.trans_eq ?_)
  congr 3
  rw [hθ]
  field

end QL
