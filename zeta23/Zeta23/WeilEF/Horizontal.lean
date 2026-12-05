/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/Horizontal.lean — Horizontal sides vanish along good heights
(instantiation of `Zeta23.WeilEF.horizontal_vanish_of_log_sq`).
-/
import Zeta23.WeilEF.FullLine

noncomputable section

namespace Zeta23
namespace WeilEF

open Complex Topology Filter Set MeasureTheory

/-- **Horizontal sides vanish** (interface for `full_line_identity`). -/
theorem horizontal_vanish {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3/2) {Cg : ℝ} (hCg : 0 < Cg) {R : ℕ → ℝ}
    (hR : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8 ∧
      ∀ s : ℂ, (s.im = R j ∨ s.im = -R j) → 1/2 ≤ s.re → s.re ≤ 2 →
        riemannZeta s ≠ 0 ∧ ‖logDeriv riemannZeta s‖ ≤ Cg * (Real.log ((j : ℝ) + 10)) ^ 2) :
    Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv completedRiemannZeta s)
        (1 - c) c (R j)) atTop (𝓝 0)
    ∧ Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv completedRiemannZeta s)
        (1 - c) c (-(R j))) atTop (𝓝 0) := by
  obtain ⟨CΓ, hCΓ, hΓ⟩ := norm_logDeriv_Gammaℝ_le
  set K : ℝ := CΓ + Cg
  have hLg1 : ∀ j : ℕ, 1 ≤ Real.log ((j : ℝ) + 10) := fun j => by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) j])
  have hright : ∀ (j : ℕ) (s : ℂ), (s.im = R j ∨ s.im = -R j) → 1/2 ≤ s.re → s.re ≤ 3/2 →
      ‖logDeriv completedRiemannZeta s‖ ≤ K * (Real.log ((j : ℝ) + 10)) ^ 2 := by
    intro j s hsim hre1 hre2
    obtain ⟨hR1, hR2, hRs⟩ := hR j
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have habs : |s.im| = R j := by
      rcases hsim with h | h <;> simp [h, abs_of_nonneg (by linarith : 0 ≤ R j)]
    have hs1 : s ≠ 1 := fun h => by rw [h, Complex.one_im, abs_zero] at habs; linarith
    obtain ⟨hζ, hLζ⟩ := hRs s hsim hre1 (by linarith)
    rw [logDeriv_completedZeta s hs1 hζ (by linarith)]
    have hGb : ‖logDeriv Complex.Gammaℝ s‖ ≤ CΓ * Real.log ((j : ℝ) + 10) := by
      have h1 := hΓ s.re s.im hre1 hre2
      rw [Complex.re_add_im, habs] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by linarith) (by linarith)) hCΓ.le)
    have hLg2 : Real.log ((j : ℝ) + 10) ≤ (Real.log ((j : ℝ) + 10)) ^ 2 := by nlinarith [hLg1 j]
    calc ‖logDeriv Complex.Gammaℝ s + logDeriv riemannZeta s‖
        ≤ ‖logDeriv Complex.Gammaℝ s‖ + ‖logDeriv riemannZeta s‖ := norm_add_le _ _
      _ ≤ CΓ * (Real.log ((j : ℝ) + 10)) ^ 2 + Cg * (Real.log ((j : ℝ) + 10)) ^ 2 :=
          add_le_add (hGb.trans (mul_le_mul_of_nonneg_left hLg2 hCΓ.le)) hLζ
      _ = K * (Real.log ((j : ℝ) + 10)) ^ 2 := by dsimp [K]; ring
  refine horizontal_vanish_of_log_sq hk hkc (by linarith) (by linarith) (K := K) (A := 1)
    (by positivity) le_rfl (j₀ := 7) (by omega) fun j => ⟨(hR j).1, fun s hsim hre1 hre2 => ?_⟩
  rw [one_mul, show ((j : ℝ) + (7 : ℕ) + 3) = (j : ℝ) + 10 by push_cast; ring]
  rcases le_or_gt (1/2 : ℝ) s.re with hx | hx
  · exact hright j s hsim hx (by linarith)
  · have hRj0 : 0 < R j := by linarith [(hR j).1, Nat.cast_nonneg (α := ℝ) j]
    have him0 : s.im ≠ 0 := by rcases hsim with h | h <;> linarith
    have hs'0 : 1 - s ≠ 0 := fun h => him0 (by have := congrArg Complex.im h; simp at this; exact this)
    have hs'1 : 1 - s ≠ 1 := fun h => him0 (by have := congrArg Complex.im h; simp at this; exact this)
    rw [show s = 1 - (1 - s) by ring, logDeriv_completedZeta_one_sub (1 - s) hs'0 hs'1, norm_neg]
    exact hright j (1 - s) (hsim.elim (fun h => Or.inr (by simp [h])) (fun h => Or.inl (by simp [h])))
      (by simp; linarith) (by simp; linarith)

end WeilEF
end Zeta23
