/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/Contour.lean — Rectangle identity for H·Λ'/Λ (instantiation of
`Zeta23.WeilEF.rectangle_identity_of` with poles `P = {0, 1}`).
-/
import Zeta23.WeilEF.GenericEF
import Zeta23.WeilEF.GoodHeights

noncomputable section

namespace Zeta23
namespace WeilEF

open Complex Topology Filter Set

/-- **Rectangle identity** at a zero-free height R: the weighted argument principle for
H·Λ'/Λ over `[1−c, c] × [−R, R]`: `(1/2πi)∮ = Σ_{|γ_ρ| < R} m_ρ H(ρ) − H(0) − H(1)`. -/
theorem rectangle_identity {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (_hc2 : c ≤ 3/2) {R : ℝ} (hR : 7 ≤ R)
    (hgood : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c →
      completedRiemannZeta s ≠ 0) :
    ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZero ρ ∧ -R < ρ.im ∧ ρ.im < R}) ∧
      RectangleIntegral' (fun s => Hfn k s * logDeriv completedRiemannZeta s)
          ((1 - c : ℝ) - R * I) ((c : ℝ) + R * I)
        = (∑ ρ ∈ Z, (zeroMult ρ : ℂ) * Hfn k ρ) - Hfn k 0 - Hfn k 1 := by
  classical
  have hPint : ∀ p ∈ ({0, 1} : Finset ℂ), 1 - c < p.re ∧ p.re < c ∧ -R < p.im ∧ p.im < R := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;> (simp; exact ⟨by linarith, by linarith, by linarith⟩)
  have hPnotZ : ∀ p ∈ ({0, 1} : Finset ℂ), p ∉ {ρ : ℂ | IsNontrivialZero ρ} := by
    intro p hp hnz; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact lt_irrefl (0 : ℝ) (by simpa using hnz.2.1)
    · exact lt_irrefl (1 : ℝ) (by simpa using hnz.2.2)
  have hf : AnalyticOnNhd ℂ completedRiemannZeta
      (Rectangle (((1 - c : ℝ) : ℂ) - R * I) ((c : ℝ) + R * I) \ (({0, 1} : Finset ℂ) : Set ℂ)) := by
    rintro s ⟨_, hsP⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at hsP
    exact Zeta23.RvM.analyticAt_completedRiemannZeta hsP.1 hsP.2
  have hZ : ∀ s, s ∉ ({0, 1} : Finset ℂ) → (completedRiemannZeta s = 0 ↔ IsNontrivialZero s) := fun s _ => by
    refine ⟨fun h0 => ?_, fun h => (Zeta23.RvM.completedRiemannZeta_eq_zero_iff_of_re_pos h.2.1).mpr h.1⟩
    have hpos : 0 < s.re := by
      by_contra h; exact Zeta23.RvM.completedRiemannZeta_ne_zero_of_re_nonpos (by linarith) h0
    have hlt : s.re < 1 := by
      by_contra h; exact Zeta23.RvM.completedRiemannZeta_ne_zero_of_one_le_re (by linarith) h0
    exact ⟨(Zeta23.RvM.completedRiemannZeta_eq_zero_iff_of_re_pos hpos).mp h0, hpos, hlt⟩
  have hpole : ∀ p ∈ ({0, 1} : Finset ℂ), ∃ cp : ℂ, cp ≠ 0 ∧
      Tendsto (fun s => (s - p) ^ (1 : ℕ) * completedRiemannZeta s) (𝓝[≠] p) (𝓝 cp) := by
    intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · refine ⟨-1, by norm_num, ?_⟩
      have h := HurwitzZeta.completedHurwitzZetaEven_residue_zero (0 : UnitAddCircle)
      norm_num at h
      exact h.congr fun s => by simp [completedRiemannZeta]
    · exact ⟨1, one_ne_zero, completedRiemannZeta_residue_one.congr fun s => by simp⟩
  obtain ⟨Z, hZcoe, hrect⟩ := rectangle_identity_of (P := {0, 1}) (m := fun _ => 1)
    (by linarith) (by linarith) hPint hPnotZ (zetaSeam.finite_window (-R) R) hf
    (differentiable_Hfn hk hkc) hZ (fun ρ hρ => ⟨by linarith [hρ.2.1], by linarith [hρ.2.2]⟩)
    hgood hpole
  refine ⟨Z, hZcoe, ?_⟩
  rw [hrect]
  have hord : ∀ ρ ∈ Z, (analyticOrderNatAt completedRiemannZeta ρ : ℂ) = (zeroMult ρ : ℂ) := by
    intro ρ hρ
    have h1 : IsNontrivialZero ρ := (by rw [← Finset.mem_coe, hZcoe] at hρ; exact hρ.1)
    rw [Zeta23.RvM.analyticOrderNatAt_completedRiemannZeta h1.2.1
      (fun h' => by have := h1.2.2; rw [h', Complex.one_re] at this; exact lt_irrefl _ this)]
  have hPsum : ∑ p ∈ ({0, 1} : Finset ℂ), ((1 : ℕ) : ℂ) * Hfn k p = Hfn k 0 + Hfn k 1 := by
    rw [Finset.sum_insert (by simp), Finset.sum_singleton]; ring
  rw [Finset.sum_congr rfl fun ρ hρ => by rw [hord ρ hρ], hPsum]; ring

end WeilEF
end Zeta23
