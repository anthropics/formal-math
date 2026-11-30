/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Real.Error
public import QL.Num.Real.Root
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # The natural and the binary logarithm -/

public section

namespace Real

variable {x y : ℝ} {a b j k n : ℕ}

/-! ## The natural logarithm -/

theorem one_le_log (h : 3 ≤ x) : 1 ≤ log x := (le_log_iff_exp_le (by linarith)).2 (exp_one_lt_three.le.trans h)

attribute [num Real.pi] pi_gt_d4 pi_lt_d4
attribute [num exp] exp_one_gt_d9 exp_one_lt_d9
attribute [num log] log_pos log_nonneg one_le_log log_two_gt_d9 log_two_lt_d9

theorem log_two_lt_one : log 2 < 1 := by linarith [log_two_lt_d9]

theorem le_log_of_two_pow_le (h : 2 ^ k ≤ x) : 0.693 * k ≤ log x := by
  have := log_le_log (by positivity) h
  rw [log_pow] at this
  nlinarith [log_two_gt_d9, k.cast_nonneg (α := ℝ)]

theorem log_le_of_le_two_pow (h0 : 0 < x) (h : x ≤ 2 ^ k) : log x ≤ 0.694 * k := by
  have := log_le_log h0 h
  rw [log_pow] at this
  nlinarith [log_two_lt_d9, k.cast_nonneg (α := ℝ)]

/-- The tangent of the logarithm at `c`. -/
theorem log_le_log_add {c : ℝ} (hx : 0 < x) (hc : 0 < c) : log x ≤ log c + (x / c - 1) := by
  linarith [log_le_sub_one_of_pos (div_pos hx hc), log_div hx.ne' hc.ne']

/-- The tangent at `e`. -/
theorem log_le_tangent_exp_one (hx : 0 < x) : log x ≤ 0.368 * x := by
  have : x / exp 1 ≤ 0.368 * x := by rw [div_le_iff₀ (exp_pos 1)]; nlinarith [exp_one_gt_d9]
  linarith [log_le_log_add hx (exp_pos 1), log_exp 1]

theorem abs_log_sub_log_le {c : ℝ} (hc : 0 < c) (hx : c ≤ x) (hy : c ≤ y) : |log x - log y| ≤ |x - y| / c := by
  have key {x y : ℝ} (hx : c ≤ x) (hy : c ≤ y) : log x - log y ≤ |x - y| / c := by
    have hy' := hc.trans_le hy
    rw [sub_le_iff_le_add']
    refine (log_le_log_add (hc.trans_le hx) hy').trans ?_
    rw [div_sub_one hy'.ne']
    gcongr log y + ?_
    exact (div_le_div_of_nonneg_right (le_abs_self _) hy'.le).trans (by gcongr)
  exact abs_sub_le_iff.2 ⟨key hx hy, abs_sub_comm y x ▸ key hy hx⟩

theorem log_one_sub_le (h0 : 0 ≤ x) (h1 : x < 1) : log (1 - x) ≤ -x - x ^ 2 / 2 := by
  have h := sum_le_hasSum (Finset.range 2) (fun i _ => by positivity)
    (hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg h0]))
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem le_log_one_sub (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : -(x + x ^ 2) ≤ log (1 - x) := by
  rw [le_log_iff_exp_le (by linarith), exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have quadratic := mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg (x := x + x ^ 2) (by positivity))
    (show 0 ≤ 1 - x by linarith)
  have rest : 0 ≤ x ^ 2 * ((1 - x) * (1 + x) ^ 2 / 2 - x) := mul_nonneg (sq_nonneg _) (by nlinarith [mul_nonneg h0 h0])
  nlinarith

theorem abs_log_le_add_sq (h : |x - 1| ≤ y) (hy : y ≤ 1 / 2) : |log x| ≤ y + y ^ 2 := by
  obtain ⟨lower, upper⟩ := abs_le.1 h
  refine abs_le.2 ⟨(le_log_one_sub ((abs_nonneg _).trans h) hy).trans (log_le_log (by linarith) (by linarith)), ?_⟩
  linarith [log_le_sub_one_of_pos (by linarith : 0 < x), sq_nonneg y]

theorem abs_log_le_two_mul (h : |x - 1| ≤ y) (hy : y ≤ 1 / 2) : |log x| ≤ 2 * y :=
  (abs_log_le_add_sq h hy).trans (by nlinarith [(abs_nonneg _).trans h])

/-- The chord of the concave function `log` over `[1/2, 1]`. -/
theorem neg_log_one_sub_le_mul (hx : x ∈ Set.Icc 0 (1 / 2 : ℝ)) : -log (1 - x) ≤ 2 * log 2 * x := by
  have chord : (1 - 2 * x) • log 1 + (2 * x) • log 2⁻¹ ≤ log ((1 - 2 * x) • (1 : ℝ) + (2 * x) • (2⁻¹ : ℝ)) :=
    strictConcaveOn_log_Ioi.concaveOn.2 (by simp) (by simp) (by linarith [hx.2]) (by linarith [hx.1]) (by ring)
  have point : (1 - 2 * x) • (1 : ℝ) + (2 * x) • (2⁻¹ : ℝ) = 1 - x := by
    simp only [smul_eq_mul]
    ring
  rw [point, log_one, log_inv, smul_eq_mul, smul_eq_mul] at chord
  linarith

theorem abs_log_log_le (h : 2 ≤ x) : |log (log x)| ≤ |log x + 1| := by
  have half_le : 2⁻¹ ≤ log x := by linarith [log_two_gt_d9, log_le_log two_pos h]
  have upper : log (log x) ≤ log x - 1 := log_le_sub_one_of_pos (by linarith)
  have lower : 1 - (log x)⁻¹ ≤ log (log x) := one_sub_inv_le_log_of_pos (by linarith)
  have inv_le : (log x)⁻¹ ≤ 2 := inv_le_of_inv_le₀ two_pos half_le
  rw [abs_of_nonneg (a := log x + 1) (by linarith), abs_le]
  constructor <;> linarith

/-! ## The binary logarithm -/

theorem logb_two_pow (k : ℕ) : logb 2 (2 ^ k) = k := by simp [logb_pow]

theorem logb_cast_two_pow (k : ℕ) : logb 2 (2 ^ k : ℕ) = k := by simp [logb_pow]

theorem logb_four : logb 2 4 = 2 := by simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using logb_two_pow 2

theorem logb_two_pow_mul (hx : 0 < x) (k : ℕ) : logb 2 (2 ^ k * x) = k + logb 2 x := by
  rw [logb_mul (by positivity) hx.ne', logb_two_pow]

theorem logb_two_mul (hx : 0 < x) : logb 2 (2 * x) = 1 + logb 2 x := by simpa using logb_two_pow_mul hx 1

theorem logb_le_iff_le_two_pow (hx : 0 < x) : logb 2 x ≤ k ↔ x ≤ 2 ^ k := by
  rw [logb_le_iff_le_rpow one_lt_two hx, rpow_natCast]

theorem le_logb_iff_two_pow_le (hx : 0 < x) : k ≤ logb 2 x ↔ 2 ^ k ≤ x := by
  rw [le_logb_iff_rpow_le one_lt_two hx, rpow_natCast]

theorem le_logb_of_two_pow_le (h : 2 ^ k ≤ x) : k ≤ logb 2 x :=
  (le_logb_iff_two_pow_le (lt_of_lt_of_le (by positivity) h)).2 h

theorem lt_logb_of_two_pow_lt (h : 2 ^ k < x) : k < logb 2 x := by
  rwa [lt_logb_iff_rpow_lt one_lt_two (lt_trans (by positivity) h), rpow_natCast]

@[bound, sign]
theorem one_le_logb (h : 2 ≤ x) : 1 ≤ logb 2 x := by simpa using le_logb_of_two_pow_le (k := 1) (by simpa)

attribute [num logb] logb_pos logb_nonneg one_le_logb

@[sign] theorem one_le_logb_natCast (h : 2 ≤ n) : 1 ≤ logb 2 n := one_le_logb (mod_cast h)

theorem logb_natCast_natCast_nonneg (b n : ℕ) : 0 ≤ logb b n := div_nonneg (log_natCast_nonneg n) (log_natCast_nonneg b)

@[bound, sign]
theorem logb_natCast_nonneg (n : ℕ) : 0 ≤ logb 2 n := logb_natCast_natCast_nonneg 2 n

theorem logb_two_le_logb (hx : 0 < x) (h : x ≤ y) : logb 2 x ≤ logb 2 y := logb_le_logb_of_le one_lt_two hx h

theorem logb_natCast_mono (h : a ≤ b) : logb 2 a ≤ logb 2 b := by
  rcases a.eq_zero_or_pos with rfl | ha
  exacts [by simpa using logb_natCast_nonneg b, logb_two_le_logb (mod_cast ha) (mod_cast h)]

theorem logb_le_mul_logb (hx : 0 < x) (h : x ≤ y ^ j) : logb 2 x ≤ j * logb 2 y :=
  (logb_two_le_logb hx h).trans_eq (logb_pow ..)

theorem log_le_logb (h : 1 ≤ x) : log x ≤ logb 2 x :=
  le_div_self (log_nonneg h) (log_pos one_lt_two) log_two_lt_one.le

theorem logb_le_mul_log (h : 1 ≤ x) : logb 2 x ≤ 1.443 * log x := by
  rw [logb, div_le_iff₀ (log_pos one_lt_two)]; nlinarith [log_nonneg h, log_two_gt_d9]

theorem logb_le_two_mul_log (h : 1 ≤ x) : logb 2 x ≤ 2 * log x := by linarith [logb_le_mul_log h, log_nonneg h]

theorem logb_le_self (h : 0 ≤ x) : logb 2 x ≤ x := by
  rcases h.eq_or_lt with rfl | h
  · simp
  rw [logb, div_le_iff₀ (log_pos one_lt_two)]
  nlinarith [log_le_tangent_exp_one h, log_two_gt_d9]

theorem logb_le_rpow {ε : ℝ} (hx : 1 ≤ x) (hε : 0 < ε) : logb 2 x ≤ 2 / ε * x ^ ε :=
  (logb_le_two_mul_log hx).trans <| by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    gcongr
    exact log_le_rpow_div (by linarith) hε

theorem two_rpow_logb (hx : 0 < x) : (2 : ℝ) ^ logb 2 x = x := rpow_logb two_pos (by norm_num) hx

end Real
