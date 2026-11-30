/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import QL.Num.Special.Exp
import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import QL.Tactic.Small

/-! # Gaussians are Schwartz functions -/

public section

namespace QL

open SchwartzMap Real
open scoped ContDiff Nat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem pow_mul_exp_le {a : ℝ} (ha : 0 < a) (N : ℕ) : ∃ C, ∀ r, 0 ≤ r → (1 + r) ^ N * exp (-a * r ^ 2) ≤ C := by
  obtain ⟨C, hC⟩ := exists_pow_le_exp_sq ha N
  refine ⟨C, fun r hr => ?_⟩
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  exact hC r hr

/-- The Gaussian `x ↦ exp(-a ‖x‖²)` as a Schwartz function. -/
@[expose] noncomputable def gaussSchwartz (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : ℝ}
    (ha : 0 < a) : 𝓢(E, ℝ) where
  toFun x := exp (-a * ‖x‖ ^ 2)
  smooth' := by exact (contDiff_const.mul (contDiff_norm_sq ℝ)).exp
  decay' k n := by
    have h : (fun x : E => -a * ‖x‖ ^ 2).HasTemperateGrowth := (Function.HasTemperateGrowth.const _).mul (by fun_prop)
    obtain ⟨l, C, hC, hl⟩ := h.norm_iteratedFDeriv_le_uniform n
    obtain ⟨D, hD⟩ := pow_mul_exp_le ha (k + l * n)
    refine ⟨n ! * (C + 1) ^ n * D, fun x => ?_⟩
    have h1 : 1 ≤ (C + 1) * (1 + ‖x‖) ^ l := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by simp))
    have := norm_iteratedFDeriv_comp_le (contDiff_exp (n := ∞)) h.1 (mod_cast le_top) x (n := n)
      (C := exp (-a * ‖x‖ ^ 2)) (D := (C + 1) * (1 + ‖x‖) ^ l)
      (fun i _ => by simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_exp])
      fun i hi hn => ((hl i hn x).trans (by gcongr; linarith)).trans (le_self_pow₀ h1 (by omega))
    calc _ ≤ (1 + ‖x‖) ^ k * (n ! * exp (-a * ‖x‖ ^ 2) * ((C + 1) * (1 + ‖x‖) ^ l) ^ n) := by
          gcongr
          · simp
          · exact this
      _ = n ! * (C + 1) ^ n * ((1 + ‖x‖) ^ (k + l * n) * exp (-a * ‖x‖ ^ 2)) := by rw [mul_pow]; ring
      _ ≤ _ := by gcongr; exact hD _ (norm_nonneg x)

@[simp] theorem gaussSchwartz_apply {a : ℝ} (ha : 0 < a) (x : E) :
    gaussSchwartz E ha x = exp (-a * ‖x‖ ^ 2) := rfl

end QL
