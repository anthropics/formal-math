/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Interval.Tactic
public import QL.Num.Round.Log
import QL.Num.Logs.Attr

/-! # The rules behind the tactic `logs`

Rules of ordered fields are read at `ℝ`: the tactic applies them without a search for instances, and its proof terms
carry none. -/

public section

attribute [at_real] le_of_lt ne_of_gt lt_of_le_of_ne' le_of_not_gt lt_of_not_ge le_trans lt_of_lt_of_le lt_of_le_of_lt
  LE.le.eq_or_lt' max_choice min_choice abs_choice
  mul_pos div_pos inv_pos_of_pos pow_pos zpow_pos add_pos add_pos_of_pos_of_nonneg add_pos_of_nonneg_of_pos abs_pos
  mul_nonneg div_nonneg inv_nonneg_of_nonneg pow_nonneg zpow_nonneg add_nonneg Nat.cast_nonneg
  mul_ne_zero div_ne_zero inv_ne_zero pow_ne_zero zpow_ne_zero neg_ne_zero
  pos_of_mul_pos_left pos_of_mul_pos_right mul_ne_zero_iff div_ne_zero_iff inv_eq_zero abs_ne_zero ne_zero_pow
  neg_nonneg_of_nonpos sub_nonneg_of_le pow_add inv_anti₀ mul_inv_cancel₀

namespace QL.Logs

open Real

variable {a b c m u v x y : ℝ} {j : ℕ}

/-! ## Certificates of linear arithmetic -/

theorem term_eq (m : ℝ) (h : a = b) : 0 ≤ m * (b - a) := by simp [h]
theorem term_le (hm : 0 ≤ m) (h : a ≤ b) : 0 ≤ m * (b - a) := mul_nonneg hm (sub_nonneg.2 h)
theorem term_lt (hm : 0 < m) (h : a < b) : 0 < m * (b - a) := mul_pos hm (sub_pos.2 h)

/-! ## Signs -/

theorem succ_pos (n : ℕ) : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.2 n.succ_pos
theorem numeral_pos (n : ℕ) (e : (n + 1 : ℕ) = a) : 0 < a := e ▸ succ_pos n
theorem ceil_pos (h : 0 < a) : (0 : ℝ) < ⌈a⌉₊ := h.trans_le (Nat.le_ceil a)
theorem one_le_cast {n : ℕ} (h : (0 : ℝ) < n) : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (Nat.cast_pos.1 h)
theorem ne_zero_of_rpow (hy : y ≠ 0) (h : a ^ y ≠ 0) : a ≠ 0 := fun e => h (by rw [e, zero_rpow hy])

/-! ## Logarithms taken apart -/

namespace Log
theorem npow (a : ℝ) {n : ℕ} (e : n = y) : log (a ^ n) = y * log a := e ▸ log_pow a n
theorem zpow (a : ℝ) {n : ℤ} (e : n = y) : log (a ^ n) = y * log a := e ▸ log_zpow a n
theorem logb (b x : ℝ) : logb b x = log x * (log b)⁻¹ := div_eq_mul_inv ..
theorem inj (ha : 0 < a) (hb : 0 < b) (h : log a ≤ log b) (h' : log b ≤ log a) : a = b :=
  log_injOn_pos ha hb (h.antisymm h')
theorem congr (h : a = b) : log a = log b := h ▸ rfl
theorem nonneg (h : 0 ≤ x - 1) : 0 ≤ log x := log_nonneg (sub_nonneg.1 h)
theorem chord (h : 0 ≤ x - 1 / 2) (h' : 0 ≤ 1 - x) : 2 * log 2 * (x - 1) ≤ log x := by
  have := neg_log_one_sub_le_mul (x := 1 - x) ⟨h', by linarith⟩
  rw [sub_sub_cancel] at this
  linarith
theorem le_of_sub_nonneg (ha : 0 < a) (h : 0 ≤ b - a) : log a ≤ log b := log_le_log ha (sub_nonneg.1 h)
theorem le_add (ha : 0 < a) (hb : 0 ≤ b) : log a ≤ log (a + b) := log_le_log ha (le_add_of_nonneg_right hb)
theorem le_add' (ha : 0 ≤ a) (hb : 0 < b) : log b ≤ log (a + b) := log_le_log hb (le_add_of_nonneg_left ha)
theorem le_max (b : ℝ) (ha : 0 < a) : log a ≤ log (max a b) := log_le_log ha (le_max_left ..)
theorem le_max' (a : ℝ) (hb : 0 < b) : log b ≤ log (max a b) := log_le_log hb (le_max_right ..)
theorem prime (p N k N' k' : ℕ) (h : Nat.ble (2 ^ k) (p ^ N) = true) (h' : Nat.ble (p ^ N') (2 ^ k') = true)
    (x : ℝ) (e : p = x) : k * log 2 ≤ N * log x ∧ N' * log x ≤ k' * log 2 := by
  subst e
  simp only [← log_pow]
  refine ⟨log_le_log (by positivity) (mod_cast Nat.le_of_ble_eq_true h), ?_⟩
  rcases (p ^ N').eq_zero_or_pos with zero | pos
  · rw [← Nat.cast_pow, zero, Nat.cast_zero, log_zero]
    exact log_nonneg (one_le_pow₀ one_le_two)
  · exact log_le_log (mod_cast pos) (mod_cast Nat.le_of_ble_eq_true h')
theorem pi : 1.6514 * log 2 ≤ log π ∧ log π ≤ 1.6516 * log 2 := by interval
end Log

/-! ## Upper bounds `|a| ≤ exp u`, also for terms that may vanish -/

/-- `|a| ≤ j exp u`; the factor `j` counts summands. -/
def Up (j : ℕ) (a u : ℝ) : Prop := |a| ≤ j * exp u

namespace Up
private theorem one : Up 1 a u ↔ |a| ≤ exp u := by simp [Up]
theorem self (a : ℝ) : Up 1 a (log a) := one.2 (log_abs a ▸ le_exp_log _)
theorem of_le (ha : 0 ≤ a) (h : a ≤ b) (hb : Up 1 b u) : Up 1 a u := (abs_le_abs_of_nonneg ha h).trans hb
theorem of_sub_nonneg (ha : 0 ≤ a) (h : 0 ≤ b - a) (hb : Up 1 b u) : Up 1 a u := of_le ha (sub_nonneg.1 h) hb
theorem of_abs_le (h : |a| ≤ b) (hb : Up 1 b u) : Up 1 a u := (h.trans (le_abs_self b)).trans hb
theorem min (h : Up 1 a u) (h' : Up 1 a v) : Up 1 a (min u v) := by rcases min_choice u v with e | e <;> rwa [e]
theorem mul (ha : Up 1 a u) (hb : Up 1 b v) : Up 1 (a * b) (u + v) := by
  rw [one] at *
  rw [abs_mul, exp_add]
  gcongr
theorem div (ha : Up 1 a u) (hb : b ≠ 0) : Up 1 (a / b) (u - log b) := by
  rw [one] at *
  rw [abs_div, exp_sub, ← log_abs, exp_log (abs_pos.2 hb)]
  gcongr
theorem npow {n : ℕ} (e : n = y) (ha : Up 1 a u) : Up 1 (a ^ n) (y * u) := by
  rw [one] at *
  rw [abs_pow, ← e, exp_nat_mul]
  gcongr
theorem rpow (hy : 0 ≤ y) (ha : Up 1 a u) : Up 1 (a ^ y) (y * u) := by
  rw [one] at *
  rw [mul_comm, exp_mul]
  exact (abs_rpow_le_abs_rpow a y).trans (rpow_le_rpow (abs_nonneg a) ha hy)
theorem sqrt (ha : Up 1 a u) : Up 1 √a (u / 2) := by
  rw [one] at *
  rw [abs_of_nonneg (sqrt_nonneg a), exp_half]
  exact sqrt_le_sqrt ((le_abs_self a).trans ha)
theorem abs (ha : Up 1 a u) : Up 1 |a| u := by rwa [Up, abs_abs]
theorem neg (ha : Up j a u) : Up j (-a) u := by rwa [Up, abs_neg]
theorem add {i : ℕ} (ha : Up i a u) (hb : Up j b v) : Up (i + j) (a + b) (max u v) := by
  unfold Up at *
  refine (abs_add_le a b).trans ((add_le_add ha hb).trans ?_)
  rw [Nat.cast_add, add_mul]
  gcongr
  exacts [le_max_left .., le_max_right ..]
theorem sub {i : ℕ} (ha : Up i a u) (hb : Up j b v) : Up (i + j) (a - b) (max u v) :=
  sub_eq_add_neg a b ▸ ha.add hb.neg
theorem sub_nonneg (h : 0 ≤ a - b) (hb : 0 ≤ b) (ha : Up j a u) : Up j (a - b) u :=
  (abs_le_abs_of_nonneg h (sub_le_self a hb)).trans ha
theorem max (ha : Up 1 a u) (hb : Up 1 b v) : Up 1 (max a b) (max u v) := by
  rw [one] at *
  exact abs_max_le_max_abs_abs.trans (max_le (ha.trans (by simp)) (hb.trans (by simp)))
theorem of_log (h : 0 ≤ log a) (ha : Up 1 a u) : Up 1 (log a) u :=
  (abs_le_abs_of_nonneg h (log_abs a ▸ log_le_self (abs_nonneg a))).trans ha.abs
theorem of_logb (h : 0 ≤ logb 2 a) (ha : Up 1 a u) : Up 1 (logb 2 a) u :=
  (abs_le_abs_of_nonneg h (logb_abs 2 a ▸ logb_le_self (abs_nonneg a))).trans ha.abs
theorem count (j : ℕ) (e : (j + 1 : ℕ) = c) (ha : Up (j + 1) a u) : Up 1 a (log c + u) := by
  rwa [one, exp_add, ← e, exp_log (succ_pos j)]
theorem log_le (ha : 0 < a) (h : a ≤ b) (hb : Up 1 b u) : log a ≤ u :=
  (log_le_iff_le_exp ha).2 (h.trans ((le_abs_self b).trans (one.1 hb)))
theorem log_lt (ha : 0 < a) (h : a < b) (hb : Up 1 b u) : log a < u :=
  (log_lt_iff_lt_exp ha).2 (h.trans_le ((le_abs_self b).trans (one.1 hb)))
theorem abs_log_le (ha : a ≠ 0) (h : Up 1 a u) : log a ≤ u := log_abs a ▸ log_le (abs_pos.2 ha) le_rfl h.abs
theorem log_le_max (h : Up 1 a u) : log a ≤ Max.max u 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  exacts [by simp, (h.abs_log_le ha).trans (le_max_left ..)]
end Up

end QL.Logs
