/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/RvM/LocalCount.lean

H-RvM's local count for Mathlib's ζ: `N(t, t+1] ≤ A₀ log(|t| + 3)` for all real `t`
(`= Zeta23.RiemannVonMangoldt.local_count` at `Z := zetaZeroConfig`; [Tit86, Thm 9.2]),
instantiated from `Zeta23.RvM.DiscCountData.local_count_of`.
-/
import Zeta23.RvM.Generic
import Zeta23.RvM.ZetaGrowth

open Complex Set Filter Topology Metric

noncomputable section

namespace Zeta23.RvM

/-- **H-RvM local count for ζ** ([Tit86, Thm 9.2]): `∃ A₀ ≥ 1, ∀ t ∈ ℝ, N(t, t+1] ≤ A₀ log(|t| + 3)`,
zeros counted with multiplicity (analytic order of Mathlib's `riemannZeta`), two-sided in `t`. -/
theorem zeta_local_zero_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ,
    (Ncount t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
  obtain ⟨A, C, hC, hgrowth⟩ := zeta_growth_right
  let D : DiscCountData :=
    { f := riemannZeta
      Zc := zetaZeroConfig
      scale := 1
      t₀ := 4
      c₀ := 1 / 3
      C := C
      A := max A 0
      hscale := le_rfl
      ht₀ := by norm_num
      hc₀ := by norm_num
      hC := hC
      hA := le_max_right _ _
      hfa := fun t ht s hs => by
        rw [Metric.mem_ball, dist_eq_norm] at hs
        have ht' : (3.5 : ℝ) ≤ |t + 1 / 2| := by
          rcases le_abs'.mp ht with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have him : |s.im - (t + 1 / 2)| < 1.9 * 1.05 := by
          have := (Complex.abs_im_le_norm (s - (2 + (t + 1 / 2 : ℝ) * I))).trans_lt hs
          simpa [Complex.sub_im] using this
        have hs1 : s ≠ 1 := by
          intro h; rw [h, Complex.one_im, zero_sub, abs_neg] at him; linarith
        exact riemannZeta_analyticOnNhd_compl_one s hs1
      hlow := fun t _ => by simpa using zeta_lower_bound_two (t + 1 / 2)
      hgrow := fun t ht s hs => by
        rw [Metric.mem_closedBall, dist_eq_norm] at hs
        have hre : (0.15 : ℝ) ≤ s.re := by
          have := (Complex.abs_re_le_norm (s - (2 + (t + 1 / 2 : ℝ) * I))).trans hs
          simp at this; linarith [(abs_le.mp this).1]
        have him_diff : |s.im - (t + 1 / 2)| ≤ 1.9 * 0.95 := by
          have := (Complex.abs_im_le_norm (s - (2 + (t + 1 / 2 : ℝ) * I))).trans hs
          simpa [Complex.sub_im] using this
        have ht' : (3.5 : ℝ) ≤ |t + 1 / 2| := by
          rcases le_abs'.mp ht with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        have hs1 : 1 ≤ ‖s - 1‖ := by
          have h1 : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
          have h2 := abs_sub_abs_le_abs_sub (t + 1 / 2) s.im
          rw [abs_sub_comm] at h2; linarith
        have hsim : |s.im| + 3 ≤ 1 * (|t| + 6) := by
          have h1 := abs_sub_abs_le_abs_sub s.im (t + 1 / 2)
          have h2 : |t + 1 / 2| ≤ |t| + 1 / 2 := by simpa using abs_add_le t (1 / 2)
          linarith
        have hbase : 1 ≤ |s.im| + 3 := by linarith [abs_nonneg s.im]
        calc ‖riemannZeta s‖ ≤ C * (|s.im| + 3) ^ A := hgrowth s hre hs1
          _ ≤ C * (1 * (|t| + 6)) ^ max A 0 := by
              refine mul_le_mul_of_nonneg_left ?_ hC.le
              exact (Real.rpow_le_rpow_of_exponent_le hbase (le_max_left _ _)).trans
                (Real.rpow_le_rpow (by linarith) hsim (le_max_right _ _))
      hlink := fun ρ hρ _ => ⟨hρ.1, rfl⟩ }
  obtain ⟨A₀, hA₀, h⟩ := D.local_count_of
  exact ⟨A₀, hA₀, fun t => by simpa [D, zetaZeroConfig_N, one_mul] using h t⟩

/-- The same, in H-RvM's vocabulary (`Z.N` at `Z := zetaZeroConfig`). -/
theorem zetaZeroConfig_local_count : ∃ A₀ : ℝ, 1 ≤ A₀ ∧ ∀ t : ℝ,
    (zetaZeroConfig.N t (t + 1) : ℝ) ≤ A₀ * Real.log (|t| + 3) := by
  simpa only [zetaZeroConfig_N] using zeta_local_zero_count

end Zeta23.RvM
