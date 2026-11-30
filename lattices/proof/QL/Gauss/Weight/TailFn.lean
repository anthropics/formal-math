/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Weight.Basic
import QL.Num.Logs.Basic

/-! # Banaszczyk's tail function -/

public section

namespace QL

open Real

variable {s t : ℝ} {n : ℕ}

/-- The function `𝔅(t) = t √(2πe) e^(-π t²)` of the tail bounds. -/
@[expose] noncomputable def tailFn (t : ℝ) : ℝ := t * √(2 * π * exp 1) * exp (-π * t ^ 2)

theorem tailFn_eq (t : ℝ) : tailFn t = t * √(2 * π) * exp (1 / 2 - π * t ^ 2) := by
  rw [tailFn, sqrt_mul (by positivity), ← exp_half, sub_eq_add_neg, exp_add, neg_mul]
  ring

theorem tailFn_nonneg (ht : 0 ≤ t) : 0 ≤ tailFn t := by unfold tailFn; positivity

theorem one_le_mul_sqrt (ht : (√(2 * π))⁻¹ ≤ t) : 1 ≤ t * √(2 * π) :=
  (inv_le_iff_one_le_mul₀ (by positivity)).1 ht

private theorem one_le_mul_sq (ht : (√(2 * π))⁻¹ ≤ t) : 1 ≤ 2 * π * t ^ 2 := by
  have := one_le_pow₀ (n := 2) (one_le_mul_sqrt ht)
  rwa [mul_pow, sq_sqrt (by positivity), mul_comm] at this

theorem tailFn_strictAntiOn : StrictAntiOn tailFn (Set.Ici (√(2 * π))⁻¹) := by
  intro x hx y _ lt
  have le := lt.le
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx
  have growth : y < x * exp (π * y ^ 2 - π * x ^ 2) := by
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hx0.le)
    have : 0 < (y - x) * (π * x * (y - x)) := mul_pos (sub_pos.2 lt) (mul_pos (by positivity) (sub_pos.2 lt))
    nlinarith [mul_nonneg (sub_nonneg.2 le) (sub_nonneg.2 (one_le_mul_sq hx))]
  logs [tailFn]

theorem tailFn_antitoneOn : AntitoneOn tailFn (Set.Ici (√(2 * π))⁻¹) := tailFn_strictAntiOn.antitoneOn

theorem tailFn_lt_one (ht : (√(2 * π))⁻¹ < t) : tailFn t < 1 := by
  have one_lt : 1 < t * √(2 * π) := (inv_lt_iff_one_lt_mul₀ (by positivity)).1 ht
  have half_sq : π * t ^ 2 = (t * √(2 * π)) ^ 2 / 2 := by rw [mul_pow, sq_sqrt (by positivity)]; ring
  rw [tailFn_eq, half_sq, ← neg_sub, exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
  refine lt_of_lt_of_le ?_ (add_one_le_exp _)
  nlinarith

theorem tailFn_one_lt : tailFn 1 < 0.1786 := by unfold tailFn; interval

theorem tailFn_one_pow_le {a : ℝ} (n : ℕ) (ha : 0.1786 ≤ a := by norm_num) : tailFn 1 ^ n ≤ a ^ n :=
  pow_le_pow_left₀ (tailFn_nonneg zero_le_one) (tailFn_one_lt.le.trans ha) n

theorem inv_sqrt_two_pi_lt : (√(2 * π))⁻¹ < 0.4 := by interval

theorem inv_sqrt_two_pi_le_one : (√(2 * π))⁻¹ ≤ 1 := inv_sqrt_two_pi_lt.le.trans (by norm_num)

/-- P02, proof of Fact 2.3 (b): outside the ball, `ρ_s(x) ≤ e^(-π t² n + n/2) ρ_(as)(x)` for `a = t √(2π)`. -/
theorem indicator_gaussianWeight_le {F : Type} [NormedAddCommGroup F] (hs : 0 < s) (ht : (√(2 * π))⁻¹ ≤ t) (x : F) :
    {x | t * √n * s ≤ ‖x‖}.indicator (gaussianWeight s) x ≤
      exp (1 / 2 - π * t ^ 2) ^ n * gaussianWeight (t * √(2 * π) * s) x := by
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
  refine Set.indicator_apply_le' (fun hx => ?_) fun _ => mul_nonneg (by positivity) (gaussianWeight_pos ..).le
  have outside : t ^ 2 * n ≤ ‖x‖ ^ 2 / s ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) (show t * √n * s ≤ ‖x‖ from hx) 2
    rwa [mul_pow, mul_pow, sq_sqrt n.cast_nonneg, ← le_div_iff₀ (by positivity)] at this
  have wider : -π * (‖x‖ ^ 2 / (t * √(2 * π) * s) ^ 2) = -(‖x‖ ^ 2 / s ^ 2 / (2 * t ^ 2)) := by
    rw [mul_pow, mul_pow, sq_sqrt (by positivity)]; field_simp
  rw [gaussianWeight, gaussianWeight, ← exp_nat_mul, ← exp_add, exp_le_exp, wider]
  generalize ‖x‖ ^ 2 / s ^ 2 = u at outside
  obtain ⟨v, rfl⟩ : ∃ v, u = 2 * t ^ 2 * v := ⟨u / (2 * t ^ 2), by field_simp⟩
  rw [mul_div_cancel_left₀ _ (by positivity)]
  have : (n : ℝ) ≤ 2 * v := le_of_mul_le_mul_left (by linarith) (show 0 < t ^ 2 by positivity)
  nlinarith [mul_nonneg (sub_nonneg.2 this) (sub_nonneg.2 (one_le_mul_sq ht))]

end QL
