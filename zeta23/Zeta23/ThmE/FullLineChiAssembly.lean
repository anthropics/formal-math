/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/FullLineChiAssembly.lean — the R → ∞ assembly of `full_line_identity_chi`
(two-character statement) from: rectangle_identity_chi (ContourChi; no pole terms),
good_heights_chi (FullLineChi), horizontal_vanish_chi (HorizontalChi),
verticals_eq_chi + zero_sum_limit_chi (FullLineChiFold), and the χ majorant pack
(FullLineChiProof).  Template: Zeta23/WeilEF/FullLineAssembly.lean.
-/
import Zeta23.ThmE.FullLineChiFold
import Zeta23.ThmE.HorizontalChi
import Zeta23.WeilEF.FullLineAssembly

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory Real Set Topology Filter DirichletCharacter
open scoped BigOperators

namespace Zeta23
namespace ThmE

open Zeta23.WeilEF

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-! ## Good heights, re-indexed (R_j ∈ [j+7, j+8]) -/

theorem exists_heights_chi (hq : 1 < q) (hprim : χ.IsPrimitive) :
    ∃ Cg : ℝ, 0 < Cg ∧ ∃ R : ℕ → ℝ, ∀ j : ℕ,
    (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8 ∧
    ∀ s : ℂ, (s.im = R j ∨ s.im = -R j) → 1 / 2 ≤ s.re → s.re ≤ 2 →
      χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ Cg * (Real.log ((q:ℝ) * ((j : ℝ) + 10))) ^ 2 := by
  obtain ⟨C, hC, h⟩ := good_heights_chi hq hprim
  obtain ⟨R, hR⟩ := exists_heights_reindex
    (P := fun x R => ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 →
      χ.LFunction s ≠ 0 ∧ ‖logDeriv χ.LFunction s‖ ≤ C * (Real.log ((q : ℝ) * x)) ^ 2)
    (j₀ := 7) (m := 7) le_rfl h
  refine ⟨C, hC, R, fun j => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hR j
  exact ⟨by norm_num at h1 ⊢; linarith, by norm_num at h2 ⊢; linarith,
    by simpa only [show (q : ℝ) * ((j : ℝ) + (7 : ℕ) + 3) = (q : ℝ) * ((j : ℝ) + 10) by push_cast; ring] using h3⟩

/-! ## Λ(·,χ) ≠ 0 on the horizontal sides (left half by the functional equation + conjugation:
Λ_sym(s,χ) = W(χ)·conj Λ_sym(1 − conj s, χ), and 1 − conj s has re = 1 − re s > 1/2, SAME im) -/

theorem completedL_ne_zero_on_horizontals (hq : 1 < q) (hprim : χ.IsPrimitive)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) {R : ℝ}
    (hL : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 → χ.LFunction s ≠ 0) :
    ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c → completedLFunction χ s ≠ 0 := by
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq hprim
  have aux : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 / 2 ≤ s.re → s.re ≤ 2 → completedLSym χ s ≠ 0 :=
    fun s him h1 h2 h0 => hL s him h1 h2 ((completedLSym_eq_zero_iff hq hprim).mp h0).1
  intro s him h1 h2 h0
  have h0' : completedLSym χ s = 0 := (completedLSym_eq_zero_iff' s).mpr h0
  rcases le_or_gt (1 / 2 : ℝ) s.re with hre | hre
  · exact aux s him hre (by linarith) h0'
  · have e1 : completedLSym χ s = rootNumber χ * completedLSym χ⁻¹ (1 - s) := by
      have := completedLSym_one_sub hprim (1 - s); rwa [sub_sub_cancel] at this
    rw [e1, completedLSym_inv_eq_conj hq hχ1, mul_eq_zero] at h0'
    rcases h0' with hW | hc
    · exact rootNumber_ne_zero hq hprim hW
    · exact aux ((starRingEnd ℂ) (1 - s)) (him.imp (fun h => by simp [h]) (fun h => by simp [h]))
        (by simp; linarith) (by simp; linarith) (by rwa [map_eq_zero] at hc)

/-! ## The full-line integrand is integrable -/

theorem integrable_FlineChi (hq : 1 < q) (hprim : χ.IsPrimitive) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    Integrable (FlineChi χ k c) := by
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq hprim
  have hχ1' : χ⁻¹ ≠ 1 := inv_ne_one hχ1
  obtain ⟨C, hC0, hC⟩ := norm_Hfn_le hk hkc
  have hφ₁b : ∀ t : ℝ, ‖Hfn k ((c : ℂ) + t * I)‖ ≤ C / (1 + t ^ 2) := fun t => hC c t (by linarith) (by linarith)
  have hφ₂b : ∀ t : ℝ, ‖Hfn k (1 - c - t * I)‖ ≤ C / (1 + t ^ 2) := fun t => by
    simpa only [← one_sub_cast, neg_sq] using hC (1 - c) (-t) (by linarith) (by linarith)
  have hG₁ := integrable_mul_logDeriv_archChi_of_decay (q := q) (parity χ) (parity_le_one' χ)
    (continuous_Hfn_line hk hkc c) hC0 hφ₁b (by linarith : (1:ℝ)/2 ≤ c) hc2
  have hG₂ := integrable_mul_logDeriv_archChi_of_decay (q := q) (parity χ) (parity_le_one' χ)
    (continuous_Hfn_reflect hk hkc c) hC0 hφ₂b (by linarith : (1:ℝ)/2 ≤ c) hc2
  refine ((hG₁.add (integrable_mul_logDeriv_L_of_decay hχ1 (continuous_Hfn_line hk hkc c) hφ₁b hc1)).add
    (hG₂.add (integrable_mul_logDeriv_L_of_decay hχ1' (continuous_Hfn_reflect hk hkc c) hφ₂b hc1))).congr
    (Eventually.of_forall fun t => ?_)
  have hre : 0 < ((c : ℂ) + t * I).re := by simp; linarith
  have hLne : χ.LFunction ((c : ℂ) + t * I) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by simp; linarith)
  have hLne' : χ⁻¹.LFunction ((c : ℂ) + t * I) ≠ 0 :=
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχ1') (by simp; linarith)
  have e1 := logDeriv_completedLSym_sub_L hq hχ1 hre hLne
  have e2 := logDeriv_completedLSym_sub_L_inv hq hχ1 hχ1' hre hLne hLne'
  simp only [FlineChi, Pi.add_apply]; linear_combination
    -Hfn k ((c : ℂ) + t * I) * e1 - Hfn k (1 - c - t * I) * (e1 + e2)

theorem tendsto_interval_FlineChi (hq : 1 < q) (hprim : χ.IsPrimitive) {k : ℝ → ℂ}
    (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2)
    {R : ℕ → ℝ} (hR : ∀ j : ℕ, (j : ℝ) ≤ R j) :
    Tendsto (fun j : ℕ => ∫ t in (-R j)..R j, FlineChi χ k c t) atTop
      (𝓝 (∫ t, FlineChi χ k c t)) :=
  tendsto_intervalIntegral_of_integrable (integrable_FlineChi hq hprim hk hkc hc1 hc2) hR

/-! ## The assembly -/

/-- **Full-line identity for L(s,χ)** (two-character form). -/
theorem full_line_identity_chi' (hq : 1 < q) (hprim : χ.IsPrimitive)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3/2) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        (Hfn k ((c:ℝ) + t * I) * logDeriv (completedLSym χ) (((c:ℝ):ℂ) + t * I)
          + Hfn k (1 - c - t * I) * logDeriv (completedLSym χ⁻¹) (((c:ℝ):ℂ) + t * I))
      = ∑' ρ : (LZeros (LSeam_of hq hprim)).carrier,
          ((LZeros (LSeam_of hq hprim)).mult ρ : ℂ) * Hfn k ρ := by
  obtain ⟨Cg, hCg, R, hR⟩ := exists_heights_chi hq hprim
  have hrect : ∀ j : ℕ, ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R j < ρ.im ∧ ρ.im < R j}) ∧
      RectangleIntegral' (fun s => Hfn k s * logDeriv (completedLSym χ) s)
        (((1 - c : ℝ) : ℂ) - R j * I) ((c : ℝ) + R j * I)
        = ∑ ρ ∈ Z, (zeroMultL χ ρ : ℂ) * Hfn k ρ := fun j =>
    rectangle_identity_chi hq hprim hk hkc hc1 hc2 (R := R j) (by linarith [(hR j).1])
      (completedL_ne_zero_on_horizontals hq hprim hc1 hc2
        (fun s him hr1 hr2 => ((hR j).2.2 s him hr1 hr2).1))
  choose Z hZ hE using hrect
  obtain ⟨hHtop, hHbot⟩ := horizontal_vanish_chi hq hprim hk hkc hc1 hc2 hCg hR
  exact full_line_limit_of hE (fun j => verticals_eq_chi hq hprim hk hkc hc1 hc2 (R j)) hHtop hHbot
    (tendsto_interval_FlineChi hq hprim hk hkc hc1 hc2 (fun j => by linarith [(hR j).1]))
    (zero_sum_limit_chi hq hprim hk hkc (fun j => ⟨(hR j).1, (hR j).2.1⟩) hZ)

end ThmE
end Zeta23
