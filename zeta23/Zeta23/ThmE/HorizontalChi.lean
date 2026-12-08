/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/HorizontalChi.lean — Horizontal sides vanish along good heights for L(s,χ)
(instantiation of `Zeta23.WeilEF.horizontal_vanish_of_log_sq`).
-/
import Zeta23.ThmE.FullLineChiProof

noncomputable section

namespace Zeta23
namespace ThmE

open Complex Topology Filter Set MeasureTheory
open Zeta23.WeilEF

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- **Horizontal sides vanish, χ-version** (used in `full_line_identity_chi`). -/
theorem horizontal_vanish_chi (hq : 1 < q) (hprim : χ.IsPrimitive) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3/2) {Cg : ℝ} (hCg : 0 < Cg) {R : ℕ → ℝ}
    (hR : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8 ∧
      ∀ s : ℂ, (s.im = R j ∨ s.im = -R j) → 1/2 ≤ s.re → s.re ≤ 2 →
        χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ Cg * (Real.log ((q:ℝ) * ((j : ℝ) + 10))) ^ 2) :
    Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv (completedLSym χ) s) (1 - c) c (R j))
      atTop (𝓝 0)
    ∧ Tendsto (fun j : ℕ => HIntegral (fun s => Hfn k s * logDeriv (completedLSym χ) s) (1 - c) c (-(R j)))
      atTop (𝓝 0) := by
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq hprim
  obtain ⟨κ, hκ1, hκdef⟩ := exists_parity' χ
  obtain ⟨Ca, hCa, harch⟩ := norm_logDeriv_archChi_le q κ hκ1
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set Lg : ℕ → ℝ := fun j => Real.log ((q : ℝ) * ((j : ℝ) + 10))
  have hLg1 : ∀ j : ℕ, 1 ≤ Lg j := fun j => by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by nlinarith [Real.exp_one_lt_d9, Nat.cast_nonneg (α := ℝ) j])
  have hLg_ge : ∀ j : ℕ, Real.log ((j : ℝ) + 10) ≤ Lg j := fun j => by
    dsimp [Lg]; rw [Real.log_mul hq0.ne' (by positivity)]
    linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ q)]
  set K : ℝ := Ca + Cg
  have harchfun : (fun z => (q : ℂ) ^ (z / 2) * DirichletCharacter.gammaFactor χ z) = archChi q κ :=
    funext fun z => by rw [hκdef z]; rfl
  have hright : ∀ (j : ℕ) (s : ℂ), (s.im = R j ∨ s.im = -R j) → 1/2 ≤ s.re → s.re ≤ 3/2 →
      ‖logDeriv (completedLSym χ) s‖ ≤ K * (Lg j) ^ 2 := by
    intro j s hsim hre1 hre2
    obtain ⟨hR1, hR2, hRs⟩ := hR j
    have hRj0 : 0 ≤ R j := by linarith [Nat.cast_nonneg (α := ℝ) j]
    obtain ⟨hL, hLL⟩ := hRs s hsim hre1 (by linarith)
    rw [logDeriv_completedLSym_split hq hχ1 (by linarith) hL, harchfun]
    have him8 : |s.im| ≤ (j : ℝ) + 8 := by
      rcases hsim with h | h <;> simp [h, abs_of_nonneg hRj0, hR2]
    have ha : ‖logDeriv (archChi q κ) s‖ ≤ Ca * Lg j := by
      have h := harch s.re s.im hre1 hre2; rw [Complex.re_add_im] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        ((Real.log_le_log (by positivity) (by linarith)).trans (hLg_ge j)) hCa.le)
    have hLg2 : Lg j ≤ Lg j ^ 2 := by nlinarith [hLg1 j]
    calc ‖logDeriv χ.LFunction s + logDeriv (archChi q κ) s‖
        ≤ ‖logDeriv χ.LFunction s‖ + ‖logDeriv (archChi q κ) s‖ := norm_add_le _ _
      _ ≤ Cg * Lg j ^ 2 + Ca * Lg j ^ 2 :=
          add_le_add hLL (ha.trans (mul_le_mul_of_nonneg_left hLg2 hCa.le))
      _ = K * Lg j ^ 2 := by dsimp [K]; ring
  refine horizontal_vanish_of_log_sq hk hkc (by linarith) (by linarith) (K := K) (A := (q : ℝ))
    (by positivity) (by linarith) (j₀ := 7) (by omega) fun j => ⟨(hR j).1, fun s hsim hre1 hre2 => ?_⟩
  rw [show ((q : ℝ) * ((j : ℝ) + (7 : ℕ) + 3)) = (q : ℝ) * ((j : ℝ) + 10) by push_cast; ring]
  rcases le_or_gt (1/2 : ℝ) s.re with hx | hx
  · exact hright j s hsim hx (by linarith)
  · set s' : ℂ := 1 - (starRingEnd ℂ) s
    have hs : s = 1 - (starRingEnd ℂ) s' := by simp [s']
    rw [hs, logDeriv_completedLSym_one_sub_conj hq hprim s', norm_neg, Complex.norm_conj]
    exact hright j s' (by simpa [s'] using hsim) (by simp [s']; linarith) (by simp [s']; linarith)

end ThmE
end Zeta23
