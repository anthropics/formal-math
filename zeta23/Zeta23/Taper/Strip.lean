/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23 — Taper/Strip.lean.
Shared `RealWindowBase` Fourier-strip bounds (consumed by both `Taper.phi` here and
`AdmWindow` / `RealWindow` in `Zeta23/ThmD/WindowCore.lean`), plus `[eq:hfbound]`
specialized to `f = φ`, `Λ_f = L/2`:
"`|φ̂(r − iy)| ≤ e^{L/4} ‖φ''‖₁ |r − iy|⁻²`" for `|y| ≤ 1/2`.
-/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Zeta23.Taper.Basic

open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform

namespace Zeta23

namespace Taper

/-- `deriv` commutes with the coercion `ℝ → ℂ` for differentiable functions. -/
theorem deriv_ofReal_comp {f : ℝ → ℝ} (hf : Differentiable ℝ f) :
    deriv (fun u => (f u : ℂ)) = fun u => ((deriv f u : ℝ) : ℂ) := by
  funext u
  exact ((hf u).hasDerivAt.ofReal_comp).deriv

/-- Minimal real `C²` window supported in `[−L/2, L/2]` with `0 ≤ f ≤ 1`, shared by `Taper.phi`
and `AdmWindow` (`Zeta23/ThmD/WindowCore.lean`). -/
structure RealWindowBase (f : ℝ → ℝ) (L : ℝ) : Prop where
  L_pos : 0 < L
  nonneg : ∀ u, 0 ≤ f u
  le_one : ∀ u, f u ≤ 1
  contDiff : ContDiff ℝ 2 f
  support : ∀ u, L / 2 ≤ |u| → f u = 0

namespace RealWindowBase
variable {f : ℝ → ℝ} {L : ℝ} (hf : RealWindowBase f L)
include hf

lemma continuous : Continuous f := hf.contDiff.continuous

lemma eq_zero_of_not_mem {u : ℝ} (hu : u ∉ Icc (-(L / 2)) (L / 2)) : f u = 0 := by
  apply hf.support
  simp only [mem_Icc, not_and_or, not_le] at hu
  rcases hu with hu | hu
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]

lemma hasCompactSupport : HasCompactSupport f :=
  HasCompactSupport.intro isCompact_Icc fun _ hu => hf.eq_zero_of_not_mem hu

lemma integrable : Integrable f :=
  hf.continuous.integrable_of_hasCompactSupport hf.hasCompactSupport

lemma fC_continuous : Continuous (fun u => (f u : ℂ)) := Complex.continuous_ofReal.comp hf.continuous

lemma fC_hasCompactSupport : HasCompactSupport (fun u => (f u : ℂ)) :=
  hf.hasCompactSupport.comp_left Complex.ofReal_zero

lemma fC_contDiff : ContDiff ℝ 2 (fun u => (f u : ℂ)) := by
  simpa [Function.comp_def] using Complex.ofRealCLM.contDiff.comp hf.contDiff

lemma fC_supp : ∀ u, (f u : ℂ) ≠ 0 → |u| ≤ L / 2 := fun u hu => by
  by_contra h
  exact hu (by rw [hf.support u (le_of_lt (not_le.mp h)), ofReal_zero])

lemma integral_le : ∫ u, f u ≤ L := by
  have hL : 0 ≤ L := hf.L_pos.le
  have hle : ∀ u, f u ≤ (Icc (-(L / 2)) (L / 2)).indicator (fun _ => (1 : ℝ)) u := fun u => by
    by_cases hu : u ∈ Icc (-(L / 2)) (L / 2)
    · rw [indicator_of_mem hu]; exact hf.le_one u
    · rw [indicator_of_notMem hu, hf.eq_zero_of_not_mem hu]
  calc ∫ u, f u ≤ ∫ u, (Icc (-(L / 2)) (L / 2)).indicator (fun _ => (1 : ℝ)) u :=
        integral_mono hf.integrable
          ((integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))) hle
    _ = L := by
        rw [integral_indicator_const _ measurableSet_Icc, measureReal_def, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]; ring

lemma norm_ft_le (z : ℂ) : ‖paperFT (fun u => (f u : ℂ)) z‖ ≤ Real.exp (|z.im| * (L / 2)) * L := by
  have hint : Integrable (fun u => (f u : ℂ)) :=
    hf.fC_continuous.integrable_of_hasCompactSupport hf.fC_hasCompactSupport
  have h := norm_paperFT_le hint hf.fC_supp z
  simp only [Complex.norm_real, Real.norm_eq_abs] at h
  refine h.trans ?_
  gcongr
  calc ∫ u, |f u| = ∫ u, f u := by congr 1 with u; exact abs_of_nonneg (hf.nonneg u)
    _ ≤ L := hf.integral_le

lemma norm_ft_mul_sq_le (z : ℂ) :
    ‖paperFT (fun u => (f u : ℂ)) z‖ * ‖z‖ ^ 2
      ≤ Real.exp (|z.im| * (L / 2)) * ∫ u, |deriv (deriv f) u| := by
  have h := norm_paperFT_mul_sq_le hf.fC_contDiff hf.fC_supp z
  have hd1 : Differentiable ℝ f := hf.contDiff.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv f) := (hf.contDiff.deriv' (n := 1)).differentiable (by norm_num)
  rw [deriv_ofReal_comp hd1, deriv_ofReal_comp hd2] at h
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

lemma norm_ft_sub_I_mul_le (r y : ℝ) (hy : |y| ≤ 1 / 2) (hz : (r : ℂ) - I * y ≠ 0) :
    ‖paperFT (fun u => (f u : ℂ)) (r - I * y)‖
      ≤ Real.exp (L / 4) * (∫ u, |deriv (deriv f) u|) / ‖(r : ℂ) - I * y‖ ^ 2 := by
  have hL : 0 ≤ L := hf.L_pos.le
  have hC1 : 0 ≤ ∫ u, |deriv (deriv f) u| := integral_nonneg fun _ => abs_nonneg _
  rw [le_div_iff₀ (by positivity)]
  refine (hf.norm_ft_mul_sq_le _).trans ?_
  gcongr
  have him : ((r : ℂ) - I * y).im = -y := by simp
  rw [him, abs_neg]
  nlinarith

end RealWindowBase

section HfPhi
variable {ϱ : ℝ → ℝ} {L w : ℝ}

/-- `Taper.phi ϱ L w` as a `RealWindowBase`. -/
lemma phi_realWindowBase (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    RealWindowBase (phi ϱ L w) L :=
  ⟨by linarith, phi_nonneg hϱ, phi_le_one hϱ, (phi_contDiff hϱ hw hwL).of_le (by norm_num),
    fun _ hu => phi_eq_zero hϱ hw hu⟩

/-- `u ↦ (φ u : ℂ)` is `C³`. -/
theorem phiC_contDiff (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ContDiff ℝ 3 (fun u => (phi ϱ L w u : ℂ)) :=
  ofRealCLM.contDiff.comp (phi_contDiff hϱ hw hwL)

theorem phiC_support (hϱ : TaperProfile ϱ) (hw : 0 < w) :
    ∀ u, (phi ϱ L w u : ℂ) ≠ 0 → |u| ≤ L / 2 := fun u hu => by
  by_contra h
  exact hu (by rw [phi_eq_zero hϱ hw (le_of_lt (not_le.mp h)), ofReal_zero])

theorem deriv_deriv_phiC (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    deriv (deriv (fun u => (phi ϱ L w u : ℂ)))
      = fun u => ((deriv (deriv (phi ϱ L w)) u : ℝ) : ℂ) := by
  have h3 := phi_contDiff hϱ hw hwL
  rw [deriv_ofReal_comp (h3.differentiable (by norm_num)),
    deriv_ofReal_comp ((h3.deriv' (n := 2)).differentiable (by norm_num))]

/-- [eq:hfbound] for φ: `‖φ̂(z)‖ · ‖z‖² ≤ e^{|Im z|·L/2} · C₁` for all complex `z`,
`C₁ = ‖φ''‖₁`. -/
theorem norm_phiHat_mul_sq_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (z : ℂ) :
    ‖phiHat ϱ L w z‖ * ‖z‖ ^ 2 ≤ Real.exp (|z.im| * (L / 2)) * C1 ϱ L w :=
  (phi_realWindowBase hϱ hw hwL).norm_ft_mul_sq_le z

/-- `∫ φ ≤ L` (since `0 ≤ φ ≤ 1` and `supp φ ⊆ [−L/2, L/2]`). -/
theorem integral_phi_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, phi ϱ L w u ≤ L :=
  (phi_realWindowBase hϱ hw hwL).integral_le

/-- [eq:hfbound] for φ, 0-th order: `‖φ̂(z)‖ ≤ e^{|Im z|·L/2} · ‖φ‖₁ ≤ e^{|Im z| L/2} · L`. -/
theorem norm_phiHat_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (z : ℂ) :
    ‖phiHat ϱ L w z‖ ≤ Real.exp (|z.im| * (L / 2)) * L :=
  (phi_realWindowBase hϱ hw hwL).norm_ft_le z

/-- The form used in [prop:tail]: for real `r` and `|y| ≤ 1/2`, `z := r − iy ≠ 0`,
`‖φ̂(r − iy)‖ ≤ e^{L/4} C₁ / ‖r − iy‖²`. -/
theorem norm_phiHat_sub_I_mul_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L)
    (r y : ℝ) (hy : |y| ≤ 1 / 2) (hz : (r : ℂ) - I * y ≠ 0) :
    ‖phiHat ϱ L w (r - I * y)‖ ≤ Real.exp (L / 4) * C1 ϱ L w / ‖(r : ℂ) - I * y‖ ^ 2 :=
  (phi_realWindowBase hϱ hw hwL).norm_ft_sub_I_mul_le r y hy hz

end HfPhi

end Taper

end Zeta23
