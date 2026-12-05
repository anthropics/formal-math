/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/ReZeroCount.lean — the Jensen half (J) of Backlund's bound:
the number of zeros of `Re ζ(σ + iT)` on `σ ∈ [1/2, 2]` is `≪ log T`,
instantiated from `Zeta23.RvM.reZeroCount_of_strip_growth`.
-/
import Zeta23.RvM.BacklundDefs
import Zeta23.RvM.LocalCount

open Complex Set Metric

noncomputable section

namespace Zeta23.RvM

/-- **(J) the Jensen half of Backlund's bound**, parametric in the growth data `(A, C)` of `ζ` to
the right of `σ = 0.15`: for `T ≥ 4`, `#{σ ∈ [1/2, 2] : Re ζ(σ+iT) = 0} ≪ log T`. -/
theorem reZeroSet_card_le_of_growth {A C : ℝ} (hC : 0 < C)
    (hgrowth : ∀ s : ℂ, (0.15 : ℝ) ≤ s.re → 1 ≤ ‖s - 1‖ →
      ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ A) :
    ∀ T : ℝ, 4 ≤ T → (reZeroSet T).Finite ∧ ((reZeroSet T).ncard : ℝ)
      ≤ (2 * (1 / Real.log ((0.9 : ℝ) / 0.8) * (Real.log (max (C / (1 / 3)) 1) + 2 * max A 0)))
          * Real.log T := by
  intro T hT
  have hne1 : ∀ z : ℂ, z ∈ Metric.ball (2 : ℂ) (1.9 * 1.05) →
      z + T * I ≠ 1 ∧ z - T * I ≠ 1 := fun z hz => by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have him : |z.im| < 1.9 * 1.05 := by
      have := Complex.abs_im_le_norm (z - 2); simp at this; linarith
    constructor <;> intro h <;> have h1 := congrArg Complex.im h <;> simp at h1 <;>
      linarith [(abs_lt.mp him).1, (abs_lt.mp him).2]
  have hre2 : (1 / 3 : ℝ) ≤ (riemannZeta (2 + T * I)).re := by
    have hsub := (Complex.abs_re_le_norm _).trans
      (norm_riemannZeta_sub_one_le (s := 2 + T * I) (by simp))
    simp at hsub; linarith [(abs_le.mp hsub).1, one_third_lt_two_sub_pi_sq_div_six]
  have hbound : ∀ s : ℂ, (0.15 : ℝ) ≤ s.re → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 * (|s.im| + 3)) ^ max A 0 := fun s hre him => by
    have hs1 : 1 ≤ ‖s - 1‖ := him.trans (by simpa using Complex.abs_im_le_norm (s - 1))
    rw [one_mul]
    exact (hgrowth s hre hs1).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg s.im]) (le_max_left _ _)) hC.le)
  obtain ⟨hfin, hcard⟩ := reZeroCount_of_strip_growth (f₁ := riemannZeta) (f₂ := riemannZeta)
    (scale := 1) (c₀ := 1 / 3) (C := C) (A := max A 0) le_rfl (by norm_num) hC (le_max_right _ _)
    (fun z hz => riemannZeta_analyticOnNhd_compl_one _ (hne1 z hz).1)
    (fun z hz => riemannZeta_analyticOnNhd_compl_one _ (hne1 z hz).2)
    (fun σ _ => by
      have h1 : (σ : ℂ) + T * I ≠ 1 := fun h => by
        have := congrArg Complex.im h; simp at this; linarith
      have h := riemannZeta_conj (s := (σ : ℂ) + T * I) h1
      rwa [show (starRingEnd ℂ) ((σ : ℂ) + T * I) = (σ : ℂ) - T * I by simp [Complex.ext_iff]] at h)
    hre2
    (fun s hre him => hbound s hre (by linarith [(abs_le.mp him).1, le_abs_self s.im]))
    (fun s hre him => hbound s hre (by linarith [(abs_le.mp him).2, neg_abs_le s.im]))
  refine ⟨hfin, hcard.trans ?_⟩
  have hlog : Real.log (1 * (|T| + 3)) ≤ 2 * Real.log T := by
    rw [one_mul, abs_of_pos (by linarith : (0 : ℝ) < T)]
    calc Real.log (T + 3) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
      _ = 2 * Real.log T := by rw [Real.log_pow]; push_cast; ring
  have hcoef : 0 ≤ 1 / Real.log ((0.9 : ℝ) / 0.8) * (Real.log (max (C / (1 / 3)) 1) + 2 * max A 0) := by
    have : 0 < Real.log ((0.9 : ℝ) / 0.8) := Real.log_pos (by norm_num)
    have : 0 ≤ Real.log (max (C / (1 / 3)) 1) := Real.log_nonneg (le_max_right _ _)
    have : 0 ≤ max A 0 := le_max_right _ _
    positivity
  calc _ ≤ (1 / Real.log ((0.9 : ℝ) / 0.8) * (Real.log (max (C / (1 / 3)) 1) + 2 * max A 0))
        * (2 * Real.log T) := mul_le_mul_of_nonneg_left hlog hcoef
    _ = _ := by ring

/-- **(J) the Jensen half of Backlund's bound**: `#{σ ∈ [1/2, 2] : Re ζ(σ+iT) = 0} ≪ log T`. -/
theorem reZeroSet_card_le : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    (reZeroSet T).Finite ∧ ((reZeroSet T).ncard : ℝ) ≤ C * Real.log T := by
  obtain ⟨A, C, hC, hgrowth⟩ := zeta_growth_right
  exact ⟨_, 4, reZeroSet_card_le_of_growth hC hgrowth⟩

end Zeta23.RvM
