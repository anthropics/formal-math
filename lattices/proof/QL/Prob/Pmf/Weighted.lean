/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Pmf.Uniform

/-! # Distributions with probabilities proportional to given weights -/

public section

namespace PMF

open Finset
open scoped ENNReal

variable {α : Type*} {d : α}

section
variable {w : α → ℝ≥0∞}

theorem weighted_apply (h0 : tsum w ≠ 0) (h : tsum w ≠ ∞) (a : α) : weighted w d a = w a * (tsum w)⁻¹ := by
  simp [weighted, h0, h]

theorem weighted_of_tsum_eq_one (h : tsum w = 1) (a : α) : weighted w d a = w a := by simp [weighted_apply, h]

theorem real_weighted (h0 : tsum w ≠ 0) (h : tsum w ≠ ∞) (a : α) :
    (weighted w d).real a = (w a).toReal / (tsum w).toReal := by
  rw [real, weighted_apply h0 h, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]

@[simp] theorem weighted_coe (μ : PMF α) : weighted μ d = μ := PMF.ext (weighted_of_tsum_eq_one μ.tsum_coe)

end

/-! ## Real weights -/

variable {w : α → ℝ}

theorem real_weighted_ofReal (h0 : ∀ a, 0 ≤ w a) (hs : Summable w) (h : 0 < tsum w) (a : α) :
    (weighted (fun a => .ofReal (w a)) d).real a = w a / tsum w := by
  have total := (ENNReal.ofReal_tsum_of_nonneg h0 hs).symm
  rw [real_weighted (by simpa [total]) (by simp [total]), total, ENNReal.toReal_ofReal (h0 a),
    ENNReal.toReal_ofReal h.le]

variable [Fintype α]

theorem real_weighted_sum (h0 : ∀ a, 0 ≤ w a) (h : 0 < ∑ a, w a) (a : α) :
    (weighted (fun a => .ofReal (w a)) d).real a = w a / ∑ b, w b := by
  rw [real_weighted_ofReal h0 .of_finite (by rwa [tsum_fintype]), tsum_fintype]

theorem sum_mul_real_weighted (h0 : ∀ a, 0 ≤ w a) (a : α) :
    (∑ b, w b) * (weighted (fun a => .ofReal (w a)) d).real a = w a := by
  rcases (sum_nonneg fun a _ => h0 a : 0 ≤ ∑ a, w a).eq_or_lt with h | h
  · rw [← h, zero_mul, (sum_eq_zero_iff_of_nonneg fun a _ => h0 a).1 h.symm a (mem_univ a)]
  · rw [real_weighted_sum h0 h, mul_div_cancel₀ _ h.ne']

end PMF
