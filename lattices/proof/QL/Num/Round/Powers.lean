/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Round.Floor
public import PaperDetails.Common.Logarithm
public import Mathlib.Data.Nat.NthRoot.Defs

/-! # The least power of two above a number -/

public section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] {x : K} {k : ℕ}

/-- The least power of `b` from `x` on is below `b x`. -/
theorem Int.zpow_clog_lt_mul {b : ℕ} (hb : 1 < b) (hx : 0 < x) : (b : K) ^ Int.clog b x < b * x := by
  have pos : (0 : K) < b := mod_cast Nat.zero_lt_of_lt hb
  simpa [zpow_sub_one₀ pos.ne', mul_inv_lt_iff₀' pos] using Int.zpow_pred_clog_lt_self hb hx

/-- The least power of two whose square is at least `x`. -/
theorem Int.sq_two_zpow_clog_mem (hx : 0 < x) : (2 ^ Int.clog 4 x) ^ 2 ∈ Set.Ico x (4 * x) := by
  rw [sq, ← mul_zpow, show (2 * 2 : K) = (4 : ℕ) by norm_num]
  exact ⟨Int.self_le_zpow_clog (by norm_num) x, mod_cast Int.zpow_clog_lt_mul (b := 4) (by norm_num) hx⟩

/-- The least power of two that is at least `r`, from `r²`. -/
theorem Int.two_zpow_clog_bounds {x : ℚ} {r : ℝ} (hr : 0 < r) (e : r ^ 2 = x) :
    r ≤ (2 ^ Int.clog 4 x : ℚ) ∧ (2 ^ Int.clog 4 x : ℚ) < 2 * r := by
  obtain ⟨lower, upper⟩ := Int.sq_two_zpow_clog_mem (x := x) (mod_cast (pow_pos hr 2).trans_eq e)
  refine ⟨le_of_sq_le_sq (e.trans_le (mod_cast lower)) (by positivity), lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_⟩
  rw [mul_pow, e]
  exact_mod_cast upper

theorem Nat.le_two_pow_size_ceil (x : K) : x ≤ 2 ^ ⌈x⌉₊.size := (le_ceil x).trans (cast_le_two_pow_size _)

namespace QL

theorem ceilLog_eq (x : K) : ceilLog x = Nat.clog 2 ⌈x⌉₊ := by
  obtain large | small := le_total 1 x
  · rw [ceilLog, Int.clog_of_one_le_right _ large, Int.toNat_natCast]
  · rw [ceilLog, Int.clog_of_right_le_one _ small, Int.toNat_neg_natCast,
      Nat.clog_of_right_le_one (Nat.ceil_le.2 (by simpa))]

@[simp] theorem ceilLog_natCast (n : ℕ) : ceilLog (n : K) = Nat.clog 2 n := by rw [ceilLog_eq, Nat.ceil_natCast]

@[norm_cast] theorem ceilLog_ratCast (q : ℚ) : ceilLog (q : K) = ceilLog q := by
  rw [ceilLog_eq, ceilLog_eq, Rat.natCeil_cast]

theorem ceilLog_le_iff : ceilLog x ≤ k ↔ x ≤ 2 ^ k := by
  rw [ceilLog_eq, Nat.clog_le_iff_le_pow one_lt_two, Nat.ceil_le]
  norm_cast

theorem ratCast_le_two_pow_ceilLog {q : ℚ} : (q : K) ≤ 2 ^ ceilLog q := ceilLog_le_iff.1 (ceilLog_ratCast q).le

theorem lt_ceilLog_iff : k < ceilLog x ↔ 2 ^ k < x := lt_iff_lt_of_le_iff_le ceilLog_le_iff

theorem le_two_pow_ceilLog (x : K) : x ≤ 2 ^ ceilLog x := ceilLog_le_iff.1 le_rfl

theorem two_pow_ceilLog_lt (h : 1 ≤ x) : 2 ^ ceilLog x < 2 * x := by
  simpa [ceilLog, Int.clog_of_one_le_right 2 h] using Int.zpow_clog_lt_mul one_lt_two (one_pos.trans_le h)

end QL
