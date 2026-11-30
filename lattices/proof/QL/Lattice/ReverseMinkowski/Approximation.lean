/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Fourier.Taylor
public import QL.Gauss.Subgauss.Basic
import QL.Gauss.Subgauss.Moments
import QL.Num.Logs.Basic

/-! # Characters of short vectors are near to polynomials

The second claim in the proof of [LRR26, Lemma 4.3], with the constant `C' = 100`.
The moment bound is that of `Gauss/Subgauss/Moments`, which differs from the printed one. -/

public section

namespace QL.ReverseMinkowski

open Real MeasureTheory
open scoped InnerProductSpace Nat

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] {μ : Measure V}

/-- The bound for the moment of order `2p`, divided by `(p!)²`; the central binomial coefficient is at most `4^p`. -/
private theorem remainder_le {r x : ℝ} (hr : 1 ≤ r) (hx : 0 ≤ x) (le : x ≤ r) {p : ℕ} (hp : 100 * r ^ 2 ≤ p) :
    (2 * p)! * (exp 1 * π * exp 1 * x ^ 2 / p) ^ p / (p ! : ℝ) ^ 2 ≤ 1 / 2 := by
  have large : 100 ≤ p := by exact_mod_cast (by nlinarith : (100 : ℝ) ≤ p)
  have binomial : ((2 * p)! : ℝ) ≤ 4 ^ p * p ! ^ 2 := by
    have central := Nat.choose_mul_factorial_mul_factorial (show p ≤ 2 * p by omega)
    rw [show 2 * p - p = p by omega, mul_assoc, ← sq] at central
    have : (2 * p).choose p ≤ 4 ^ p := (Nat.choose_le_two_pow ..).trans_eq (pow_mul 2 2 p)
    exact_mod_cast central.ge.trans (Nat.mul_le_mul_right _ this)
  have ratio : 4 * (exp 1 * π * exp 1 * x ^ 2 / p) ≤ 0.93 := by
    have constant : 4 * (exp 1 * π * exp 1) ≤ 93 := by interval
    have square : x ^ 2 ≤ r ^ 2 := by gcongr
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg x]
  calc (2 * p)! * (exp 1 * π * exp 1 * x ^ 2 / p) ^ p / (p ! : ℝ) ^ 2
      ≤ 4 ^ p * p ! ^ 2 * (exp 1 * π * exp 1 * x ^ 2 / p) ^ p / (p ! : ℝ) ^ 2 := by gcongr
    _ = (4 * (exp 1 * π * exp 1 * x ^ 2 / p)) ^ p := by rw [mul_pow]; field
    _ ≤ 0.93 ^ p := by gcongr
    _ ≤ 0.93 ^ 100 := pow_le_pow_of_le_one (by norm_num) (by norm_num) large
    _ ≤ 1 / 2 := by norm_num

/-- The character of `w` has squared distance at most `1/2` from its Taylor polynomial with `p ≥ 100 r²` terms. -/
theorem integral_norm_sub_eeTaylor_sq_le (h : Subgauss μ id √(exp 1)) {r : ℝ} (hr : 1 ≤ r) {w : V} (hw : ‖w‖ ≤ r)
    {p : ℕ} (hp : 100 * r ^ 2 ≤ p) : ∫ x, ‖ee ⟪w, x⟫_ℝ - eeTaylor p ⟪w, x⟫_ℝ‖ ^ 2 ∂μ ≤ 1 / 2 := by
  have p_pos : 0 < p := by exact_mod_cast (by nlinarith : (0 : ℝ) < p)
  obtain ⟨integrable, moment⟩ := h.integral_inner_pow_two_mul_le aemeasurable_id (by positivity) w p_pos
  rw [sq_sqrt (exp_pos 1).le] at moment
  have taylor (x : V) : ‖ee ⟪w, x⟫_ℝ - eeTaylor p ⟪w, x⟫_ℝ‖ ^ 2 ≤ (2 * π * ⟪x, w⟫_ℝ) ^ (2 * p) / p ! ^ 2 := by
    grw [norm_ee_sub_eeTaylor_le]
    rw [div_pow, ← pow_mul', pow_mul, sq_abs, ← pow_mul, real_inner_comm]
  calc _ ≤ ∫ x, (2 * π * ⟪x, w⟫_ℝ) ^ (2 * p) / p ! ^ 2 ∂μ :=
        integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _) (integrable.div_const _) (.of_forall taylor)
    _ ≤ (2 * p)! * (exp 1 * π * exp 1 * ‖w‖ ^ 2 / p) ^ p / p ! ^ 2 := by
        rw [integral_div]
        exact div_le_div_of_nonneg_right moment (sq_nonneg _)
    _ ≤ 1 / 2 := remainder_le hr (norm_nonneg w) hw hp

end QL.ReverseMinkowski
