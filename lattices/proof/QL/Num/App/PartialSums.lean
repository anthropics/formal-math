/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Series
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import QL.Num.Logs.Basic
import QL.Num.Round.Places
import QL.Num.Special.Choose

/-! # The errors of partial sums of the series of `ln` and `exp` -/

public section

namespace QL

open Real

private theorem abs_lnSeries_sub_le (n : ℕ) {y : ℚ} (lower : 1 / 2 ≤ y) (upper : y ≤ 1) :
    |lnSeries n y - log y| ≤ 2⁻¹ ^ n := by
  have near : |1 - (y : ℝ)| ≤ 2⁻¹ := by num
  have tail := abs_log_sub_add_sum_range_le (near.trans_lt two_inv_lt_one) n
  rw [sub_sub_cancel] at tail
  calc _ = |∑ i ∈ Finset.range n, (1 - (y : ℝ)) ^ (i + 1) / (i + 1) + log y| := by
        rw [lnSeries, ← abs_neg]
        push_cast
        ring_nf
    _ ≤ 2⁻¹ ^ (n + 1) / 2⁻¹ := tail.trans (by gcongr; linarith)
    _ = _ := by ring

/-- The power of two is split off, and both logarithms are approximated by the series. -/
theorem abs_lnWithin_sub_le (b : ℕ) {u : ℚ} (hu : 0 < u) : |lnWithin b u - log u| ≤ 2⁻¹ ^ b := by
  let e := Int.clog 2 u
  let n := b + 1 + (e.natAbs + 1).size
  have pos : (0 : ℚ) < 2 ^ e := by positivity
  have upper : u / 2 ^ e ≤ 1 := (div_le_one pos).2 (mod_cast Int.self_le_zpow_clog (b := 2) one_lt_two u)
  have lower : 1 / 2 ≤ u / 2 ^ e := (le_div_iff₀ pos).2
    (by linarith [(mod_cast Int.zpow_clog_lt_mul one_lt_two hu : (2 : ℚ) ^ e < 2 * u)])
  have split : log u = log (u / 2 ^ e : ℚ) - e * log (1 / 2 : ℚ) := by
    push_cast
    rw [log_div (by positivity) (by positivity), log_zpow, one_div, log_inv]
    ring
  have count : 1 + |(e : ℝ)| ≤ 2 ^ (e.natAbs + 1).size := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs, add_comm]
    exact_mod_cast (Nat.lt_size_self _).le
  rw [lnWithin, cast_toPlaces]
  refine abs_toPlaces_succ_sub_le ?_
  calc _ = |(lnSeries n (u / 2 ^ e) - log (u / 2 ^ e : ℚ)) - e * (lnSeries n (1 / 2) - log (1 / 2 : ℚ))| := by
        rw [split, Rat.cast_sub, Rat.cast_mul, Rat.cast_intCast]
        congr 1
        ring
    _ ≤ 2⁻¹ ^ n + |(e : ℝ)| * 2⁻¹ ^ n := by
        refine (abs_sub ..).trans ?_
        rw [abs_mul]
        gcongr
        exacts [abs_lnSeries_sub_le n lower upper, abs_lnSeries_sub_le n le_rfl (by norm_num)]
    _ = (1 + |(e : ℝ)|) * 2⁻¹ ^ n := by ring
    _ ≤ _ := mul_half_pow_le count (add_comm ..).le

theorem abs_expSeries_sub_le {x : ℚ} {n : ℕ} (le : |(x : ℝ)| ≤ n) (a : ℕ) :
    |expSeries (6 * n + a + 1) x - exp x| ≤ 2⁻¹ ^ a := by
  simpa [expSeries] using abs_sum_pow_div_factorial_sub_le le a

end QL
