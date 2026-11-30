/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The majority of independent trials -/

namespace Crypto

/-- The mean of `g k`, `k` the number of successes in `r` independent trials of chance `p`. -/
@[expose] public def binomialMean (p : ℝ) : (r : ℕ) → (g : ℕ → ℝ) → ℝ
  | 0, g => g 0
  | r + 1, g => p * binomialMean p r (fun k => g (k + 1)) + (1 - p) * binomialMean p r g

variable {p : ℝ} {r : ℕ}

theorem binomialMean_mono (h₀ : 0 ≤ p) (h₁ : p ≤ 1) {f g : ℕ → ℝ} (h : ∀ k, f k ≤ g k) :
    binomialMean p r f ≤ binomialMean p r g := by
  induction r generalizing f g with
  | zero => exact h 0
  | succ r ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih fun k => h (k + 1)) h₀)
      (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.2 h₁))

/-- The second moment. -/
theorem binomialMean_sq (a b c : ℝ) :
    binomialMean p r (fun k => a + b * (k - c) ^ 2) = a + b * ((r * p - c) ^ 2 + r * p * (1 - p)) := by
  induction r generalizing c with
  | zero => simp [binomialMean]
  | succ r ih =>
    have (k : ℕ) : ((k + 1 : ℕ) : ℝ) - c = k - (c - 1) := by push_cast; ring
    simp only [binomialMean, this, ih]; push_cast; ring

/-- The majority has the outcome that each trial has with probability `1 / 2 + δ` (Chebyshev's inequality). -/
public theorem le_binomialMean_majority (hr : 0 < r) (range : 0 ≤ p ∧ p ≤ 1) {δ : ℝ} (gap : 0 < δ)
    {b : Prop} [Decidable b] (h : 1 / 2 + δ ≤ if b then p else 1 - p) :
    1 - 1 / (4 * δ ^ 2 * r) ≤ binomialMean p r fun k => if r < 2 * k ↔ b then 1 else 0 := by
  have pos : (0 : ℝ) < r := by positivity
  refine .trans ?_ ((binomialMean_sq ..).ge.trans (binomialMean_mono range.1 range.2
    (f := fun k => 1 + -(1 / (δ * r) ^ 2) * (k - r * p) ^ 2) fun k => ?_))
  · have variance : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * p - 1)]
    have : 1 / (δ * r) ^ 2 * (r * (p * (1 - p))) ≤ 1 / (δ * r) ^ 2 * (r * (1 / 4)) := by gcongr
    rw [show 1 / (4 * δ ^ 2 * r) = 1 / (δ * r) ^ 2 * (r * (1 / 4)) by field_simp]
    linarith
  split
  · have : 0 ≤ 1 / (δ * r) ^ 2 * (k - r * p) ^ 2 := by positivity
    linarith
  · next wrong =>
    have far : δ * r ≤ |k - r * p| := by
      split at h
      · have : (2 * k : ℝ) ≤ r := by exact_mod_cast Nat.le_of_not_lt fun lt => wrong (iff_of_true lt ‹b›)
        exact le_abs.2 (.inr (by nlinarith))
      · have : (r : ℝ) < 2 * k := by exact_mod_cast by_contra fun le => wrong (iff_of_false le ‹¬b›)
        exact le_abs.2 (.inl (by nlinarith))
    have : 1 ≤ 1 / (δ * r) ^ 2 * (k - r * p) ^ 2 := by
      rw [one_div_mul_eq_div, one_le_div (by positivity), ← sq_abs (k - r * p)]
      gcongr
    linarith

end Crypto
