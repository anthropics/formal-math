/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Round.Powers
public import QL.Num.Real.Log
public import Mathlib.Data.Nat.Size

/-! # Rounded logarithms against `logb`: `Nat.log`, `clog`, `log2`, `size`, `ceilLog` -/

public section

namespace Real

variable {x : ℝ} {k n : ℕ}

theorem natLog_bounds (b n : ℕ) : (Nat.log b n : ℝ) ≤ logb b n ∧ logb b n < Nat.log b n + 1 :=
  natFloor_logb_natCast b n ▸ ⟨Nat.floor_le (logb_natCast_natCast_nonneg b n), Nat.lt_floor_add_one _⟩

theorem clog_bounds (b n : ℕ) : logb b n ≤ Nat.clog b n ∧ Nat.clog b n < logb b n + 1 :=
  natCeil_logb_natCast b n ▸ ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (logb_natCast_natCast_nonneg b n)⟩

theorem clog_eq_ceil_logb (n : ℕ) : Nat.clog 2 n = ⌈logb 2 n⌉₊ := by simpa using (natCeil_logb_natCast 2 n).symm

theorem ceil_logb_le_iff (hx : 0 < x) : ⌈logb 2 x⌉₊ ≤ k ↔ x ≤ 2 ^ k := by rw [Nat.ceil_le, logb_le_iff_le_two_pow hx]

theorem clog_le_two_mul_logb (h : 2 ≤ n) : Nat.clog 2 n ≤ 2 * logb 2 n := by
  linarith [show Nat.clog 2 n < logb 2 n + 1 from (clog_bounds 2 n).2, one_le_logb_natCast h]

theorem log_natCast_le_clog (n : ℕ) : log n ≤ Nat.clog 2 n := by
  rcases n.eq_zero_or_pos with rfl | h
  exacts [by simp, (log_le_logb (mod_cast h)).trans (clog_bounds 2 n).1]

theorem log2_bounds (n : ℕ) : (n.log2 : ℝ) ≤ logb 2 n ∧ logb 2 n < n.log2 + 1 := Nat.log2_eq_log_two ▸ natLog_bounds 2 n

theorem size_bounds (n : ℕ) : logb 2 n ≤ n.size ∧ n.size ≤ logb 2 n + 1 := by
  refine ⟨(clog_bounds 2 n).1.trans (mod_cast Nat.clog_le_size 2 n), ?_⟩
  rcases n.eq_zero_or_pos with rfl | h
  · simp
  · rw [add_comm, ← logb_two_mul (mod_cast h)]
    exact le_logb_of_two_pow_le (mod_cast Nat.two_pow_size_le_two_mul h)

theorem floor_log_le_size (n : ℕ) : ⌊log n⌋₊ ≤ n.size :=
  (Nat.floor_le_of_le (log_natCast_le_clog n)).trans (Nat.clog_le_size 2 n)

attribute [num Nat.clog] clog_bounds
attribute [num Nat.log] natLog_bounds
attribute [num Nat.log2] log2_bounds
attribute [num Nat.size] size_bounds Nat.lt_size_self

end Real

namespace QL

open Real

theorem ceilLog_eq_ceil_logb {x : ℝ} (hx : 0 < x) : ceilLog x = ⌈logb 2 x⌉₊ :=
  eq_of_forall_ge_iff fun _ => ceilLog_le_iff.trans (ceil_logb_le_iff hx).symm

@[num ceilLog] theorem ceilLog_bounds {x : ℝ} (h : 1 ≤ x) : logb 2 x ≤ ceilLog x ∧ ceilLog x < logb 2 x + 1 :=
  ceilLog_eq_ceil_logb (one_pos.trans_le h) ▸ ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (logb_nonneg one_lt_two h)⟩

@[num ceilLog] theorem ceilLog_rat_bounds {q : ℚ} (h : 1 ≤ q) : logb 2 q ≤ ceilLog q ∧ ceilLog q < logb 2 q + 1 :=
  ceilLog_ratCast (K := ℝ) q ▸ ceilLog_bounds (mod_cast h)

theorem ceil_logb_two {x : ℚ} (h : 1 ≤ x) : ⌈Real.logb 2 x⌉ = ceilLog x := by
  have h1 : (1 : ℝ) ≤ x := mod_cast h
  rw [← ceilLog_ratCast (K := ℝ), ceilLog_eq_ceil_logb (one_pos.trans_le h1),
    Int.natCast_ceil_eq_ceil (Real.logb_nonneg one_lt_two h1)]

theorem half_pow_ceilLog_le {η : ℚ} (hη : 0 < η) : (2⁻¹ : ℝ) ^ ceilLog η⁻¹ ≤ η := by
  simpa using (Rat.cast_le (K := ℝ)).2 (inv_le_of_inv_le₀ hη (le_two_pow_ceilLog _))

end QL
