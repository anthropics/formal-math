/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Algo.Field.Center.Basic

/-! # A distinguisher for noisy samples is an oracle with a hidden center

A step of [PRS17, Lemma 5.4]; its two estimates are hypotheses. -/

public section

namespace QL.OHCP

open Real

/-- The error rate `g √(x² + d²)`; `x` is `exp(t)` times the distance, `g = r/q`. -/
@[expose] noncomputable def rate (g d x : ℝ) : ℝ := √((g * x) ^ 2 + (g * d) ^ 2)

variable {k κ : ℕ} {p : ℝ → ℝ} {pInf g d t t' α ϱ L L' : ℝ} {c : EuclideanSpace ℝ (Fin k)}

theorem le_rate (g d x : ℝ) : g * x ≤ rate g d x := le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

theorem rate_exp_pos (hg : 0 < g) : 0 < rate g d (exp t) := (mul_pos hg (exp_pos t)).trans_le (le_rate ..)

theorem rate_exp_mono (hg : 0 < g) (le : t ≤ t') : rate g d (exp t) ≤ rate g d (exp t') := by
  unfold rate
  gcongr

/-- The ratio of two rates is at most `exp (t' - t)`. -/
theorem rate_exp_div_le (hg : 0 < g) (le : t ≤ t') : rate g d (exp t') / rate g d (exp t) ≤ exp (t' - t) := by
  rw [div_le_iff₀ (rate_exp_pos hg), rate, rate, ← sqrt_sq (exp_pos (t' - t)).le, ← sqrt_mul (by positivity), mul_add,
    ← mul_pow, mul_left_comm, ← exp_add, sub_add_cancel]
  gcongr
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (one_le_exp (sub_nonneg.2 le)))

/-- `p β` is the probability that a test accepts samples of error rate `β`, and `pInf` that for uniform ones. -/
theorem hidden_of_rate (mem : ∀ β, p β ∈ Set.Icc 0 1) (inf_mem : pInf ∈ Set.Icc 0 1) (hκ : 2 ≤ κ) (hg : 0 < g)
    (hα : √2 * (g * d) = α) (le_one : α ≤ 1) (gap : 1 / κ ≤ p α - pInf) (hϱ : ϱ ≤ d) (upper : ‖c‖ ≤ ϱ)
    (lower : exp (-κ) ≤ g * ‖c‖) (hL : L ≤ κ)
    (late : ∀ t, κ * log 2 ≤ t → |p (rate g d (exp t * ‖c‖)) - pInf| ≤ L * exp (-t)) (hL' : L' ∈ Set.Icc 0 (κ / 2 : ℝ))
    (ratio : ∀ t t', t ≤ t' → |p (rate g d (exp t)) - p (rate g d (exp t'))| ≤ L' * (exp (t' - t) - 1))
    {O : (Fin k → ℚ) × ℕ → PMF Bool} (calls : ∀ z i, ‖toSpace z - c‖ ≤ (1 + 1 / κ) * ϱ →
      (O (z, i)).prob {true} = p (rate g d (exp (i * Delta k κ) * ‖toSpace z - c‖))) :
    Hidden κ ϱ O c (fun t => p (rate g d (exp t))) pInf (log (d / ‖c‖)) := by
  have κ_ge : (2 : ℝ) ≤ κ := mod_cast hκ
  have c_pos : 0 < ‖c‖ := (mul_pos_iff_of_pos_left hg).1 ((exp_pos _).trans_le lower)
  have d_pos : 0 < d := c_pos.trans_le (upper.trans hϱ)
  refine
    { upper, inf_mem, lower := ?_, mem _ := mem _, accepts z i ne near := ?_
      nonneg := log_nonneg ((one_le_div c_pos).2 (upper.trans hϱ)), peak := ?_, decay t _ := ?_, lipschitz t t' := ?_ }
  · have small : g * d ≤ 1 := by nlinarith [one_le_sqrt.2 (one_le_two (α := ℝ)), mul_pos hg d_pos]
    refine le_of_mul_le_mul_left ?_ hg
    calc g * (exp (-κ) * ϱ) ≤ exp (-κ) * (g * d) := by rw [mul_left_comm]; gcongr
      _ ≤ exp (-κ) * 1 := by gcongr
      _ ≤ _ := by rwa [mul_one]
  · rw [calls z i near, exp_add, exp_log (norm_pos_iff.2 (sub_ne_zero.2 ne))]
  · have peak : rate g d (exp (log (d / ‖c‖) + log ‖c‖)) = α := by
      rw [← log_mul (by positivity) c_pos.ne', div_mul_cancel₀ _ c_pos.ne', exp_log d_pos, rate, ← two_mul,
        sqrt_mul zero_le_two, sqrt_sq (by positivity), hα]
    rwa [peak]
  · rw [exp_add, exp_log c_pos]
    exact decay_of_late (mem _) inf_mem (by linarith) hL (late t)
  · rw [← add_sub_add_right_eq_sub t t' (log ‖c‖)]
    exact lipschitz_of_ratio (f := fun t => p (rate g d (exp t))) (fun _ => mem _) κ_ge hL'.1 (by linarith [hL'.2])
      ratio _ _

end QL.OHCP
