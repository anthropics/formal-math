/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Real.Log
public import Mathlib.NumberTheory.Harmonic.Bounds
import QL.Comb.Sums

/-! # Sums of inverse powers against integrals -/

public section

open Finset

theorem Finset.sum_inv_le_harmonic {t : Finset ℕ} (h : 0 ∉ t) : ∑ n ∈ t, (n : ℝ)⁻¹ ≤ harmonic #t := by
  refine (sum_le_sum_range_card (fun a b ha hab => inv_anti₀ (by positivity) (mod_cast hab)) h).trans_eq ?_
  simp [harmonic]

namespace Real

variable {c : ℝ}

private theorem log_div_eq_sum (hc : 0 < c) (n : ℕ) :
    log ((c + n) / c) = ∑ i ∈ range n, log ((c + 1 + i) / (c + i)) := by
  simp (disch := positivity) only [log_div]
  simpa [add_assoc, add_comm (1 : ℝ)] using (sum_range_sub (fun i : ℕ => log (c + i)) n).symm

theorem sum_one_div_le_log (hc : 0 < c) (n : ℕ) : ∑ i ∈ range n, 1 / (c + 1 + i) ≤ log ((c + n) / c) :=
  log_div_eq_sum hc n ▸ sum_le_sum fun i _ => (one_sub_inv_le_log_of_pos (by positivity)).trans_eq' (by field)

/-- The sum of `x ^ (-k - 1)` against its integral. -/
theorem mul_sum_one_div_pow_le (hc : 0 < c) (k n : ℕ) :
    k * ∑ i ∈ range n, 1 / (c + i + 1) ^ (k + 1) ≤ 1 / c ^ k - 1 / (c + n) ^ k := by
  have step {x : ℝ} (hx : 0 < x) : k * (1 / (x + 1) ^ (k + 1)) + 1 / (x + 1) ^ k ≤ 1 / x ^ k :=
    calc _ = (1 + k * (1 / (x + 1))) / (x + 1) ^ k := by field_simp; ring
      _ ≤ (1 + k * (1 / x)) / (x + 1) ^ k := by gcongr; linarith
      _ ≤ (1 + 1 / x) ^ k / (x + 1) ^ k := by gcongr; exact one_add_mul_le_pow (by linarith [one_div_pos.2 hx]) k
      _ = _ := by
        rw [← div_pow, ← one_div_pow]
        congr 1
        field_simp
  simpa [mul_sum] using sum_range_le_sub (n := n) (fun i : ℕ => 1 / (c + i) ^ k) fun i _ =>
    le_sub_iff_add_le.2 (by simpa [add_assoc] using step (x := c + i) (by positivity))

theorem tsum_one_div_pow_le (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    ∑' i : ℕ, 1 / (c + i + 1) ^ (k + 1) ≤ 1 / (k * c ^ k) := by
  refine tsum_le_of_sum_range_le (fun _ => by positivity) fun n => ?_
  rw [mul_comm, ← div_div, le_div_iff₀' (by positivity)]
  exact (mul_sum_one_div_pow_le hc k n).trans (sub_le_self _ (by positivity))

end Real
