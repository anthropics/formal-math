/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/LocalCountChi.lean — two-sided local zero count for `L(s, χ)`:
`N_χ(t, t+1] ≤ A₀ log(|t|+3)` for all real `t`, derived from the `q`-uniform count
`localCountChi_uniform_proof` (one absolute `A₀`, `log(q(|t|+3))`), instantiated from
`Zeta23.RvM.DiscCountData.local_count_large`.
-/
import Zeta23.ThmE.LGrowth
import Zeta23.RvM.Generic

open Complex Set DirichletCharacter

noncomputable section

namespace Zeta23
namespace ThmE

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-! ## The q-UNIFORM count (one absolute A₀ for every primitive χ mod q > 1) -/

/-- **q-uniform local count**: ONE absolute `A₀` with
`N_χ(t,t+1] ≤ A₀·log(q(|t|+3))` for every primitive `χ mod q > 1`, instantiated from
`RvM.DiscCountData.local_count_large`. -/
theorem localCountChi_uniform_proof : ∃ A₀ : ℝ, 1 ≤ A₀ ∧
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), 1 < q → χ.IsPrimitive →
    ∀ t : ℝ, (NcountL χ t (t + 1) : ℝ) ≤ A₀ * Real.log (q * (|t| + 3)) := by
  set A₁ : ℝ := 2 / Real.log ((0.95 : ℝ) / 0.84) * (Real.log (max ((8 : ℝ) / (1 / 3)) 1) + 2 * 1)
  refine ⟨max 1 A₁, le_max_left _ _, fun q _ χ hq1 hprim t => ?_⟩
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq1 hprim
  have hs : LSeam χ := LSeam_of hq1 hprim
  let D : RvM.DiscCountData :=
    { f := χ.LFunction
      Zc := LZeros hs
      scale := (q : ℝ)
      t₀ := 0
      c₀ := 1 / 3
      C := 8
      A := 1
      hscale := by exact_mod_cast hq1.le
      ht₀ := le_rfl
      hc₀ := by norm_num
      hC := by norm_num
      hA := zero_le_one
      hfa := fun _ _ s _ => LFunction_analyticOnNhd hχ1 s (Set.mem_univ _)
      hlow := fun _ _ => LFunction_lower_bound_two (by simp)
      hgrow := fun t _ s hs' => by
        rw [Metric.mem_closedBall, dist_eq_norm] at hs'
        have hre : (0.15 : ℝ) ≤ s.re := by
          have := (Complex.abs_re_le_norm (s - (2 + (t + 1 / 2 : ℝ) * I))).trans hs'
          simp at this; linarith [(abs_le.mp this).1]
        have hsim : |s.im| + 3 ≤ |t| + 6 := by
          have h1 := (Complex.abs_im_le_norm (s - (2 + (t + 1 / 2 : ℝ) * I))).trans hs'
          simp at h1
          have h2 := abs_sub_abs_le_abs_sub s.im (t + 1 / 2)
          have h3 : |t + 1 / 2| ≤ |t| + 1 / 2 := by simpa using abs_add_le t (1 / 2)
          linarith
        rw [Real.rpow_one]
        calc ‖χ.LFunction s‖ ≤ 8 * q * (|s.im| + 3) := LFunction_growth_right_uniform hχ1 hre
          _ ≤ 8 * ((q : ℝ) * (|t| + 6)) := by
              have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
              nlinarith
      hlink := fun ρ hρ _ => by
        rw [LZeros_carrier] at hρ
        exact ⟨hρ.1, by rw [LZeros_mult]; rfl⟩ }
  have h := D.local_count_large (t := t) (abs_nonneg t)
  rw [show D.Zc.N t (t + 1) = NcountL χ t (t + 1) from LZeros_N hs t (t + 1)] at h
  have hq1' : (1 : ℝ) ≤ q := by exact_mod_cast hq1.le
  have hlog0 : 0 ≤ Real.log ((q : ℝ) * (|t| + 3)) :=
    Real.log_nonneg (by nlinarith [abs_nonneg t])
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hlog0)

/-- **Local count for L(s,χ)**, two-sided (per-χ constant; from the q-uniform count:
`log(q(|t|+3)) = log q + log(|t|+3) ≤ (1 + log q)·log(|t|+3)` as `log(|t|+3) ≥ 1`). -/
theorem localCountChi (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ, (NcountL χ t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
  obtain ⟨A₀, hA₀, h⟩ := localCountChi_uniform_proof
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hq)
  have hlogq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq.le)
  refine ⟨A₀ * (1 + Real.log q), by nlinarith, fun t => ?_⟩
  have hlog3 := RvM.one_le_log_scale_add_three (scale := 1) le_rfl t
  rw [one_mul] at hlog3
  have hsplit : Real.log (q * (|t| + 3)) = Real.log q + Real.log (|t| + 3) :=
    Real.log_mul hq0.ne' (by linarith [abs_nonneg t])
  calc (NcountL χ t (t + 1) : ℝ) ≤ A₀ * Real.log (q * (|t| + 3)) := h q χ hq hprim t
    _ = A₀ * (Real.log q + Real.log (|t| + 3)) := by rw [hsplit]
    _ ≤ A₀ * ((1 + Real.log q) * Real.log (|t| + 3)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith); nlinarith
    _ = A₀ * (1 + Real.log q) * Real.log (|t| + 3) := by ring

end ThmE
end Zeta23
