/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/QuarticWindow/Moments.lean — the moments of the quartic window vs their scale-free limits
(consumed by the J_T limit in Zeta23/XiPrime/Window.lean).

All generic edge/moment/autocorrelation machinery lives in `Zeta23/ThmD/ModWindow.lean`; this file
instantiates `mod_moment_close` and `autocorr_phiMsq_close` for `fQ`/`vQuartic` and exports the
Params-level bounds `aV_quartic_close`, `bV_quartic_close`, `gV_quartic_close`, and
`localHypsCoreQ_eventually`.
-/
import Zeta23.XiPrime.QuarticWindow.Quartic

noncomputable section

open Real Set MeasureTheory Filter Topology

namespace Zeta23
namespace XiPrime

variable {ϱ : ℝ → ℝ} {L w : ℝ}

private lemma fQ_sq_core (hL : 0 < L) {u : ℝ} (hu : u ∈ Icc (-(L / 2)) (L / 2)) :
    fQ L u ^ 2 = vQuartic (u / L) := by
  rw [fQ, Real.sq_sqrt (le_max_left _ _),
    max_eq_right (vQuartic_pos (core_mem hL (abs_le.mpr ⟨hu.1, hu.2⟩))).le]

private lemma abs_vQuartic_le_one {s : ℝ} (hs : s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    |vQuartic s| ≤ 1 := by
  rw [abs_of_nonneg (vQuartic_pos hs).le]; exact vQuartic_le_one _

/-- |L⁻¹∫φ_Q² − ∫v| ≤ 2w/L. -/
theorem aQ_close (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    |L⁻¹ * (∫ u, phiM (fQ L) ϱ L w u ^ 2) - 2777 / 3000| ≤ 2 * w / L := by
  have h := mod_moment_close (f := fQ L) (v := vQuartic) (w := w) (k := 1) hϱ (by linarith)
    (by linarith) one_pos (fun u hu => fQ_sq_core (by linarith) hu) continuous_vQuartic.continuousOn
    (fun _ hs => abs_vQuartic_le_one hs)
  simp only [mul_one, pow_one, integral_vQuartic] at h
  exact h

/-- |L⁻¹∫φ_Q⁴ − ∫v²| ≤ 2w/L. -/
theorem bQ_close (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    |L⁻¹ * (∫ u, phiM (fQ L) ϱ L w u ^ 4) - 518783 / 600000| ≤ 2 * w / L := by
  have h := mod_moment_close (f := fQ L) (v := vQuartic) (w := w) (k := 2) hϱ (by linarith)
    (by linarith) two_pos (fun u hu => fQ_sq_core (by linarith) hu) continuous_vQuartic.continuousOn
    (fun _ hs => abs_vQuartic_le_one hs)
  rw [integral_vQuartic_sq] at h
  exact h

/-- **|g_{φ_Q}(y) − L·vConv vQuartic (y/L)| ≤ 4w for y ∈ [0, L]** (g = φ_Q² ⋆ φ_Q²). -/
theorem autocorr_phiMQsq_close (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) {y : ℝ}
    (hy0 : 0 ≤ y) (hyL : y ≤ L) :
    |Params.autocorr (fun u => phiM (fQ L) ϱ L w u ^ 2) y - L * vConv vQuartic (y / L)| ≤ 4 * w := by
  have hL : 0 < L := by linarith
  refine autocorr_phiMsq_close (modFactor_fQ hL) hϱ (by linarith) (by linarith)
    (fun u hu => fQ_sq_core hL hu) continuous_vQuartic (fun _ hs => (vQuartic_pos hs).le)
    (fun _ _ => vQuartic_le_one _) hy0 hyL ?_
  have hsub := intervalIntegral.integral_comp_div (a := -(L / 2)) (b := L / 2 - y)
    (f := fun s => vQuartic s * vQuartic (s + y / L)) hL.ne'
  rw [show -(L / 2) / L = -(1 : ℝ) / 2 by field_simp,
    show (L / 2 - y) / L = 1 / 2 - y / L by field_simp, smul_eq_mul] at hsub
  rw [vConv, ← hsub]
  exact intervalIntegral.integral_congr fun u _ => by simp only [add_div]

/-! ### Params-level exports -/

variable {P : Params}

theorem aV_quartic_close (hP : P.Valid) {T : ℝ} (hwL : 8 * P.w ≤ P.L T) :
    |AdmWindow.av (P.phiV vQuartic T) (P.L T) - 2777 / 3000| ≤ 2 * P.w / P.L T := by
  rw [phiV_quartic_eq]; exact aQ_close hP.taper hP.one_le_w hwL

theorem bV_quartic_close (hP : P.Valid) {T : ℝ} (hwL : 8 * P.w ≤ P.L T) :
    |AdmWindow.bv (P.phiV vQuartic T) (P.L T) - 518783 / 600000| ≤ 2 * P.w / P.L T := by
  rw [phiV_quartic_eq]; exact bQ_close hP.taper hP.one_le_w hwL

/-- b_V ≥ 1/2 (indeed ≥ 518783/600000 − 1/4) as soon as 8w ≤ L. -/
theorem bV_quartic_ge_half (hP : P.Valid) {T : ℝ} (hwL : 8 * P.w ≤ P.L T) :
    1 / 2 ≤ AdmWindow.bv (P.phiV vQuartic T) (P.L T) := by
  have h := bV_quartic_close hP hwL
  have hL : 0 < P.L T := by linarith [hP.one_le_w]
  have hq : 2 * P.w / P.L T ≤ 1 / 4 := by rw [div_le_iff₀ hL]; linarith
  linarith [(abs_le.mp h).1]

theorem gV_quartic_close_at (hP : P.Valid) {T : ℝ} (hwL : 8 * P.w ≤ P.L T) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) (P.L T)) :
    |AdmWindow.gv (P.phiV vQuartic T) y - P.L T * vConv vQuartic (y / P.L T)| ≤ 4 * P.w := by
  rw [phiV_quartic_eq]; exact autocorr_phiMQsq_close hP.taper hP.one_le_w hwL hy.1 hy.2

theorem gV_quartic_close (hP : P.Valid) :
    ∀ᶠ T in atTop, ∀ y ∈ Icc (0 : ℝ) (P.L T),
      |AdmWindow.gv (P.phiV vQuartic T) y - P.L T * vConv vQuartic (y / P.L T)| ≤ 4 * P.w := by
  filter_upwards [Params.eventually_w8 hP] with T h8 y hy
  exact gV_quartic_close_at hP h8 hy

theorem gV_quartic_continuous (hP : P.Valid) {T : ℝ} (hwL : 8 * P.w ≤ P.L T) :
    Continuous (AdmWindow.gv (P.phiV vQuartic T)) :=
  (admWindow_phiV_quartic hP hwL).gv_continuous

/-- The §5 `LocalHypsCore` for the quartic data. -/
theorem localHypsCoreQ_eventually (hP : P.Valid) :
    ∃ T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      PrimeSide.LocalHypsCore (cQ P.ϱ) (P.toSetting T) (AdmWindow.localFun (P.phiV vQuartic T) (P.L T)) := by
  have hl : Tendsto l atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const (by positivity))
  have hL : Tendsto P.L atTop atTop := hl.const_mul_atTop hP.lam_pos
  have hX : ∀ᶠ T in atTop, 1 ≤ P.X T := by
    filter_upwards [hL.eventually_ge_atTop 0] with T h
    simpa [Params.X] using Real.one_le_exp h
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((hl.eventually_ge_atTop 1).and
    ((hL.eventually_ge_atTop (8 * P.w)).and hX))
  refine ⟨T₀, fun T hT => ?_⟩
  obtain ⟨h1, h8, hX1⟩ := hT₀ T hT
  exact AdmWindow.localHypsCore (P.toSetting T) (admWindow_phiV_quartic hP h8) hP.lam_pos hP.lam_le_one
    h1 hX1 (bV_quartic_ge_half hP h8)

end XiPrime
end Zeta23

end
