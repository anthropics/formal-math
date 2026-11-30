/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QL.Num.Real.Log
import QL.Comb.Sums

/-! # Closeness on the logarithmic scale -/

public section

/-- `x = y e^(±d)`, that is, `x / y > 0` and `|ln(x / y)| ≤ d`, for `y ≠ 0`. -/
@[expose] def QL.LogNear (d x y : ℝ) : Prop := ∃ t, |t| ≤ d ∧ x = Real.exp t * y

namespace QL.LogNear

open Real

variable {d d' δ x x' y y' z : ℝ}

/-! ## Rules for numbers of any sign -/

theorem exponent_nonneg (h : LogNear d x y) : 0 ≤ d := have ⟨_, le, _⟩ := h; (abs_nonneg _).trans le

theorem mono (h : LogNear d x y) (le : d ≤ d') : LogNear d' x y := h.imp fun _ => .imp_left le.trans'

theorem refl (x : ℝ) (hd : 0 ≤ d := by positivity) : LogNear d x x := ⟨0, by simpa, by simp⟩

theorem symm (h : LogNear d x y) : LogNear d y x := by
  obtain ⟨t, le, rfl⟩ := h
  exact ⟨-t, by rwa [abs_neg], by simp [exp_neg]⟩

theorem trans (h : LogNear d x y) (h' : LogNear d' y z) : LogNear (d + d') x z := by
  obtain ⟨t, le, rfl⟩ := h
  obtain ⟨t', le', rfl⟩ := h'
  exact ⟨t + t', (abs_add_le ..).trans (add_le_add le le'), by rw [exp_add, mul_assoc]⟩

theorem mul (h : LogNear d x y) (h' : LogNear d' x' y') : LogNear (d + d') (x * x') (y * y') := by
  obtain ⟨t, le, rfl⟩ := h
  obtain ⟨t', le', rfl⟩ := h'
  exact ⟨t + t', (abs_add_le ..).trans (add_le_add le le'), by rw [exp_add, mul_mul_mul_comm]⟩

theorem inv (h : LogNear d x y) : LogNear d x⁻¹ y⁻¹ := by
  obtain ⟨t, le, rfl⟩ := h
  exact ⟨-t, by rwa [abs_neg], by rw [exp_neg, mul_inv]⟩

theorem div (h : LogNear d x y) (h' : LogNear d' x' y') : LogNear (d + d') (x / x') (y / y') := by
  simpa only [div_eq_mul_inv] using h.mul h'.inv

theorem const_mul (h : LogNear d x y) (z : ℝ) : LogNear d (z * x) (z * y) := by simpa using (refl z le_rfl).mul h

theorem mul_const (h : LogNear d x y) (z : ℝ) : LogNear d (x * z) (y * z) := by simpa using h.mul (refl z le_rfl)

theorem div_const (h : LogNear d x y) (z : ℝ) : LogNear d (x / z) (y / z) := by simpa using h.div (refl z le_rfl)

theorem div_one_iff (hy : y ≠ 0) : LogNear d (x / y) 1 ↔ LogNear d x y :=
  ⟨fun h => by simpa [hy] using h.mul_const y, fun h => by simpa [hy] using h.div_const y⟩

theorem pow (h : LogNear d x y) (k : ℕ) : LogNear (k * d) (x ^ k) (y ^ k) := by
  obtain ⟨t, le, rfl⟩ := h
  exact ⟨k * t, by grw [abs_mul, Nat.abs_cast, le], by rw [exp_nat_mul, mul_pow]⟩

theorem sq (h : LogNear d x y) : LogNear (2 * d) (x ^ 2) (y ^ 2) := h.pow 2

theorem of_abs_sub_le (h : |x - y| ≤ d) : LogNear d (exp x) (exp y) := ⟨x - y, h, by rw [← exp_add, sub_add_cancel]⟩

theorem of_abs_log_sub_le (hx : 0 < x) (hy : 0 < y) (h : |log x - log y| ≤ d) : LogNear d x y := by
  simpa only [exp_log hx, exp_log hy] using of_abs_sub_le h

theorem abs_log_sub_le (h : LogNear d x y) (hy : y ≠ 0) : |log x - log y| ≤ d := by
  obtain ⟨t, le, rfl⟩ := h
  rwa [log_mul (exp_ne_zero t) hy, log_exp, add_sub_cancel_right]

/-- The form `x = y e^{±d}`. -/
theorem iff_abs_log_div_le (hy : y ≠ 0) : LogNear d x y ↔ 0 < x / y ∧ |log (x / y)| ≤ d := by
  refine ⟨?_, fun ⟨pos, le⟩ => ⟨_, le, by rw [exp_log pos, div_mul_cancel₀ _ hy]⟩⟩
  rintro ⟨t, le, rfl⟩
  simpa [hy, exp_pos] using le

theorem abs_log_div_le (h : LogNear d x y) (hy : y ≠ 0) : |log (x / y)| ≤ d := ((iff_abs_log_div_le hy).1 h).2

/-- A relative error `δ ≤ 1/2`. -/
theorem of_relative (h : |x - y| ≤ δ * |y|) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) : LogNear (δ * (1 + δ)) x y := by
  obtain rfl | hy := eq_or_ne y 0
  · exact ⟨0, by simpa using by positivity, by simpa using h⟩
  have ratio : |x / y - 1| ≤ δ := by rwa [div_sub_one hy, abs_div, div_le_iff₀ (abs_pos.2 hy)]
  exact (iff_abs_log_div_le hy).2 ⟨by linarith [abs_le.1 ratio], (abs_log_le_add_sq ratio h1).trans_eq (by ring)⟩

theorem exists_eq (h : LogNear d x y) (h1 : d ≤ 1) : ∃ θ : ℝ, |θ| ≤ 2 * d ∧ x = (1 + θ) * y := by
  obtain ⟨t, le, rfl⟩ := h
  exact ⟨exp t - 1, (abs_exp_sub_one_le (le.trans h1)).trans (by gcongr), by ring⟩

theorem abs_sub_le (h : LogNear d x y) (h1 : d ≤ 1) : |x - y| ≤ 2 * d * |y| := by
  obtain ⟨θ, le, rfl⟩ := h.exists_eq h1
  grw [add_mul, one_mul, add_sub_cancel_left, abs_mul, le]

theorem abs_div_sub_one_le (h : LogNear d x y) (hy : y ≠ 0) (h1 : d ≤ 1) : |x / y - 1| ≤ 2 * d := by
  obtain ⟨θ, le, rfl⟩ := h.exists_eq h1
  simpa [hy] using le

/-! ## Rules for nonnegative numbers -/

theorem le (h : LogNear d x y) (hy : 0 ≤ y := by positivity) : x ≤ exp d * y := by
  obtain ⟨t, le, rfl⟩ := h
  grw [le_of_abs_le le]

theorem ge (h : LogNear d x y) (hy : 0 ≤ y := by positivity) : exp (-d) * y ≤ x := by
  obtain ⟨t, le, rfl⟩ := h
  grw [neg_le_of_abs_le le]

theorem nonneg (h : LogNear d x y) (hy : 0 ≤ y) : 0 ≤ x := le_trans (by positivity) h.ge

theorem pos (h : LogNear d x y) (hy : 0 < y) : 0 < x := lt_of_lt_of_le (by positivity) h.ge

theorem iff (hy : 0 < y) : LogNear d x y ↔ exp (-d) * y ≤ x ∧ x ≤ exp d * y := by
  refine ⟨fun h => ⟨h.ge, h.le⟩, fun ⟨lower, upper⟩ => ?_⟩
  have ratio_pos : 0 < x / y := div_pos (lt_of_lt_of_le (by positivity) lower) hy
  refine (iff_abs_log_div_le hy.ne').2 ⟨ratio_pos, ?_⟩
  rw [abs_le, le_log_iff_exp_le ratio_pos, log_le_iff_le_exp ratio_pos, le_div_iff₀ hy, div_le_iff₀ hy]
  exact ⟨lower, upper⟩

theorem of_bounds (lower : exp (-d) * y ≤ x) (upper : x ≤ exp d * y) (hd : 0 ≤ d := by positivity)
    (hy : 0 ≤ y := by positivity) : LogNear d x y := by
  obtain rfl | pos := hy.eq_or_lt
  · exact (by linarith : 0 = x) ▸ refl 0
  · exact (iff pos).2 ⟨lower, upper⟩

theorem of_mem (h : x ∈ Set.Icc (y * (1 - δ)) (y * (1 + δ))) (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2)
    (hy : 0 ≤ y := by positivity) : LogNear (2 * δ) x y :=
  (of_relative (by grw [abs_of_nonneg hy, abs_le]; constructor <;> linarith [h.1, h.2]) h0 h1).mono (by nlinarith)

theorem tsum {ι : Type*} {f g : ι → ℝ} (h : ∀ i, LogNear d (f i) (g i)) (hg : Summable g) (g0 : ∀ i, 0 ≤ g i)
    (hd : 0 ≤ d := by positivity) : LogNear d (∑' i, f i) (∑' i, g i) := by
  have hf : Summable f := (hg.mul_left (exp d)).of_nonneg_of_le (fun i => (h i).nonneg (g0 i)) fun i => (h i).le (g0 i)
  refine of_bounds ?_ ?_ hd (tsum_nonneg g0) <;> rw [← tsum_mul_left]
  exacts [(hg.mul_left _).tsum_le_tsum (fun i => (h i).ge (g0 i)) hf,
    hf.tsum_le_tsum (fun i => (h i).le (g0 i)) (hg.mul_left _)]

/-- The denominators of a series are replaced by a common one. -/
theorem tsum_div {ι : Type*} {f c : ι → ℝ} (hf : Summable f) (f0 : ∀ i, 0 ≤ f i) (hc : ∀ i, LogNear d (c i) y)
    (hy : 0 < y) (hd : 0 ≤ d := by positivity) : LogNear d (∑' i, f i * (c i)⁻¹) ((∑' i, f i) * y⁻¹) :=
  tsum_mul_right (f := f) ▸ tsum (fun i => (hc i).inv.const_mul _) (hf.mul_right _)
    (fun i => mul_nonneg (f0 i) (by positivity)) hd

end QL.LogNear
