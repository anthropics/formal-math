/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmD/WindowCore.lean — the test-family facts of §5 for an ARBITRARY admissible window
(the generic half of "BridgeD").

Paper §7.1: "Propositions 5.1–5.5 hold verbatim for any even C_c² window with the same support
and derivative norms."  We package such a window as `AdmWindow v L w c` (even, `0 ≤ v ≤ 1`,
`C²`, `supp v ⊆ [−L/2, L/2]`, `‖v'‖₁, ‖(v²)'‖₁ ≤ 2`, `‖v''‖₁, ‖(v²)''‖₁ ≤ c/w`, `c ≥ 4`,
`1 ≤ w`, `8w ≤ L`) and derive, ONCE via `RealWindow`, everything `LocalHypsCore` asks of the
data `(v̂, (v²)^, v⋆v, v²⋆v², a, b)` for both `v` and `v²`.
-/
import Zeta23.Taper
import Zeta23.Poisson
import Zeta23.PrimeSideA.Basic
import Zeta23.PiFacts

noncomputable section

open Complex MeasureTheory Real Set Filter Topology

namespace Zeta23

/-- An admissible window for §5 (paper §2 test family minus the flat top; §7.1). -/
structure AdmWindow (v : ℝ → ℝ) (L w c : ℝ) : Prop where
  one_le_w : 1 ≤ w
  w8 : 8 * w ≤ L
  four_le_c : 4 ≤ c
  even : ∀ u, v (-u) = v u
  nonneg : ∀ u, 0 ≤ v u
  le_one : ∀ u, v u ≤ 1
  contDiff : ContDiff ℝ 2 v
  support : ∀ u, L / 2 ≤ |u| → v u = 0
  l1_deriv : ∫ u, |deriv v u| ≤ 2
  l1_deriv_sq : ∫ u, |deriv (fun u => v u ^ 2) u| ≤ 2
  l1_deriv2 : ∫ u, |deriv (deriv v) u| ≤ c / w
  l1_deriv2_sq : ∫ u, |deriv (deriv (fun u => v u ^ 2)) u| ≤ c / w

namespace AdmWindow

/-! ## The data attached to a window -/

section Defs
variable (v : ℝ → ℝ) (L : ℝ)

/-- `v̂` (paper Fourier convention), complex argument. -/
def vHat (z : ℂ) : ℂ := paperFT (fun u => (v u : ℂ)) z
/-- `v̂` restricted to ℝ (real-valued since `v` is real and even). -/
def vHatR (r : ℝ) : ℝ := (vHat v r).re
/-- `V := (v²)^`. -/
def VPhi (z : ℂ) : ℂ := paperFT (fun u => (((v u) ^ 2 : ℝ) : ℂ)) z
def VPhiR (r : ℝ) : ℝ := (VPhi v r).re
/-- `A_v := v ⋆ v`. -/
def Av (y : ℝ) : ℝ := Params.autocorr v y
/-- `g_v := v² ⋆ v²`. -/
def gv (y : ℝ) : ℝ := Params.autocorr (fun u => v u ^ 2) y
/-- `a := L⁻¹ ∫ v²`, `b := L⁻¹ ∫ v⁴`. -/
def av : ℝ := L⁻¹ * ∫ u, v u ^ 2
def bv : ℝ := L⁻¹ * ∫ u, v u ^ 4

/-- The abstract local data of the window (`LocalFun`). -/
def localFun : PrimeSide.LocalFun := ⟨vHatR v, VPhiR v, Av v, gv v, av v L, bv v L⟩

end Defs

/-! ## Shared `RealWindow` Fourier machinery (instantiated for both `v` and `v²`) -/

private structure RealWindow (f : ℝ → ℝ) (L w c : ℝ) : Prop
    extends Taper.RealWindowBase f L where
  w_pos : 0 < w
  even : ∀ u, f (-u) = f u
  l1_deriv : ∫ u, |deriv f u| ≤ 2
  l1_deriv2 : ∫ u, |deriv (deriv f) u| ≤ c / w

namespace RealWindow
variable {f : ℝ → ℝ} {L w c : ℝ} (hf : RealWindow f L w c)
include hf

private abbrev ft (f : ℝ → ℝ) (z : ℂ) : ℂ := paperFT (fun u => (f u : ℂ)) z
private abbrev ftR (f : ℝ → ℝ) (r : ℝ) : ℝ := (ft f r).re

lemma abs_ftR_le_L (r : ℝ) : |ftR f r| ≤ L :=
  (Complex.abs_re_le_norm _).trans (by simpa using hf.norm_ft_le (r : ℂ))

lemma abs_ftR_mul_abs_le (r : ℝ) : |ftR f r| * |r| ≤ 2 := by
  have h := Taper.norm_paperFT_mul_le (hf.fC_contDiff.of_le (by norm_num)) hf.fC_supp (r : ℂ)
  rw [Taper.deriv_ofReal_comp (hf.contDiff.differentiable (by norm_num))] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul] at h
  calc |ftR f r| * |r| ≤ ‖ft f r‖ * |r| :=
        mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg r)
    _ ≤ ∫ u, |deriv f u| := h
    _ ≤ 2 := hf.l1_deriv

lemma abs_ftR_mul_sq_le (r : ℝ) : |ftR f r| * r ^ 2 ≤ c / w := by
  have h := hf.norm_ft_mul_sq_le (r : ℂ)
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul, sq_abs] at h
  calc |ftR f r| * r ^ 2 ≤ ‖ft f r‖ * r ^ 2 :=
        mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (sq_nonneg r)
    _ ≤ ∫ u, |deriv (deriv f) u| := h
    _ ≤ c / w := hf.l1_deriv2

lemma abs_ftR_le_psiA (p : PrimeSide.Setting) (hL : p.L = L) (hw : p.w = w) (r : ℝ) :
    |ftR f r| ≤ PrimeSide.psiA c p r := by
  unfold PrimeSide.psiA
  rw [hL, hw]
  split_ifs with hr
  · exact hf.abs_ftR_le_L r
  · have hra : 0 < |r| := abs_pos.mpr hr
    refine le_min (hf.abs_ftR_le_L r) (le_min ?_ ?_)
    · rw [le_div_iff₀ hra]; exact hf.abs_ftR_mul_abs_le r
    · rw [le_div_iff₀ (by have := hf.w_pos; positivity), show w * r ^ 2 = r ^ 2 * w by ring,
        ← mul_assoc, ← le_div_iff₀ hf.w_pos]
      exact hf.abs_ftR_mul_sq_le r

lemma ft_ofReal (r : ℝ) : ft f r = (ftR f r : ℂ) := Taper.paperFT_ofReal_eq_re hf.even r

lemma ftR_even (r : ℝ) : ftR f (-r) = ftR f r := by
  simp only [ftR, ft, Complex.ofReal_neg, Taper.paperFT_neg_of_even hf.even]

lemma ftR_continuous : Continuous (ftR f) :=
  (Taper.contDiff_re_paperFT_ofReal hf.fC_continuous hf.fC_hasCompactSupport 0).continuous

lemma ftR_contDiff_one : ContDiff ℝ 1 (ftR f) :=
  Taper.contDiff_re_paperFT_ofReal hf.fC_continuous hf.fC_hasCompactSupport 1

lemma ftR_sq_eq (r : ℝ) : ((ftR f r) ^ 2 : ℂ) = paperFT (fun u => (Params.autocorr f u : ℂ)) r := by
  have h := Taper.paperFT_autocorr hf.even hf.continuous hf.hasCompactSupport r
  change paperFT (fun u => (Params.autocorr f u : ℂ)) r = ft f r ^ 2 at h
  rw [hf.ft_ofReal r] at h
  exact h.symm

lemma integrable_ftR_sq : Integrable (fun r => ftR f r ^ 2) :=
  (Taper.integrable_re_paperFT_sq_and hf.fC_contDiff hf.fC_supp).1

lemma integrable_ftR_sq_mul_abs : Integrable (fun r => ftR f r ^ 2 * |r|) :=
  (Taper.integrable_re_paperFT_sq_and hf.fC_contDiff hf.fC_supp).2

lemma integral_ftR_sq_mul_cos (y : ℝ) :
    ∫ r, ftR f r ^ 2 * Real.cos (r * y) = 2 * π * Params.autocorr f y :=
  Taper.integral_mul_cos_of_paperFT_eq (A := Params.autocorr f) (G := fun r => ftR f r ^ 2)
    (Taper.autocorr_continuous_of_even hf.even hf.continuous hf.hasCompactSupport)
    (Taper.autocorr_integrable_of_even hf.even hf.continuous hf.hasCompactSupport)
    hf.integrable_ftR_sq
    (fun r => by rw [← hf.ftR_sq_eq r]; push_cast; ring) y

lemma integral_ftR_sq : ∫ r, ftR f r ^ 2 = 2 * π * Params.autocorr f 0 := by
  have h := hf.integral_ftR_sq_mul_cos 0
  simpa only [mul_zero, Real.cos_zero, mul_one] using h

end RealWindow

variable {v : ℝ → ℝ} {L w c : ℝ}

/-! ## Elementary consequences of admissibility -/

section Basic
variable (hW : AdmWindow v L w c)
include hW

lemma w_pos : 0 < w := lt_of_lt_of_le one_pos hW.one_le_w
lemma L_pos : 0 < L := by linarith [hW.one_le_w, hW.w8]
lemma two_w_le : 2 * w ≤ L := by linarith [hW.one_le_w, hW.w8]
lemma c_nonneg : 0 ≤ c := le_trans (by norm_num) hW.four_le_c

lemma sq_even (u : ℝ) : v (-u) ^ 2 = v u ^ 2 := by rw [hW.even]

lemma sq_eq_zero (u : ℝ) (hu : L / 2 ≤ |u|) : v u ^ 2 = 0 := by
  rw [hW.support u hu, zero_pow two_ne_zero]

lemma sq_le_self (u : ℝ) : v u ^ 2 ≤ v u := by
  have h0 := hW.nonneg u; have h1 := hW.le_one u; nlinarith

private lemma toRealWindow : RealWindow v L w c :=
  ⟨⟨hW.L_pos, hW.nonneg, hW.le_one, hW.contDiff, hW.support⟩,
    hW.w_pos, hW.even, hW.l1_deriv, hW.l1_deriv2⟩

private lemma sqToRealWindow : RealWindow (fun u => v u ^ 2) L w c :=
  ⟨⟨hW.L_pos, fun _ => sq_nonneg _, fun u => (hW.sq_le_self u).trans (hW.le_one u),
    hW.contDiff.pow 2, hW.sq_eq_zero⟩,
    hW.w_pos, hW.sq_even, hW.l1_deriv_sq, hW.l1_deriv2_sq⟩

lemma continuous : Continuous v := hW.toRealWindow.continuous
lemma eq_zero_of_not_mem {u : ℝ} (hu : u ∉ Icc (-(L / 2)) (L / 2)) : v u = 0 :=
  hW.toRealWindow.eq_zero_of_not_mem hu
lemma hasCompactSupport : HasCompactSupport v := hW.toRealWindow.hasCompactSupport
lemma support_subset : Function.support v ⊆ Icc (-(L / 2)) (L / 2) := fun _ hu => by
  by_contra h; exact hu (hW.eq_zero_of_not_mem h)
lemma integrable : Integrable v := hW.toRealWindow.integrable
lemma sq_hasCompactSupport : HasCompactSupport (fun u => v u ^ 2) := hW.sqToRealWindow.hasCompactSupport
lemma sq_continuous : Continuous (fun u => v u ^ 2) := hW.sqToRealWindow.continuous

lemma integrable_pow {n : ℕ} (hn : 0 < n) : Integrable (fun u => v u ^ n) :=
  (hW.continuous.pow n).integrable_of_hasCompactSupport
    (hW.hasCompactSupport.comp_left (g := (· ^ n)) (by simp [zero_pow hn.ne']))

lemma integral_le : ∫ u, v u ≤ L := hW.toRealWindow.integral_le
lemma integral_sq_le : ∫ u, v u ^ 2 ≤ L := hW.sqToRealWindow.integral_le

lemma vC_continuous : Continuous (fun u => (v u : ℂ)) := hW.toRealWindow.fC_continuous
lemma vC_hasCompactSupport : HasCompactSupport (fun u => (v u : ℂ)) := hW.toRealWindow.fC_hasCompactSupport
lemma vC_contDiff : ContDiff ℝ 2 (fun u => (v u : ℂ)) := hW.toRealWindow.fC_contDiff
lemma vC_supp : ∀ u, (v u : ℂ) ≠ 0 → |u| ≤ L / 2 := hW.toRealWindow.fC_supp

lemma vSqC_continuous : Continuous (fun u => (((v u) ^ 2 : ℝ) : ℂ)) := hW.sqToRealWindow.fC_continuous
lemma vSqC_hasCompactSupport : HasCompactSupport (fun u => (((v u) ^ 2 : ℝ) : ℂ)) := hW.sqToRealWindow.fC_hasCompactSupport
lemma vSqC_contDiff : ContDiff ℝ 2 (fun u => (((v u) ^ 2 : ℝ) : ℂ)) := hW.sqToRealWindow.fC_contDiff
lemma vSqC_supp : ∀ u, (((v u) ^ 2 : ℝ) : ℂ) ≠ 0 → |u| ≤ L / 2 := hW.sqToRealWindow.fC_supp

end Basic

/-! ## [eq:hfbound]-type pointwise bounds for `v̂` and `V` -/

section Bounds
variable (hW : AdmWindow v L w c)
include hW

lemma norm_vHat_le (z : ℂ) : ‖vHat v z‖ ≤ Real.exp (|z.im| * (L / 2)) * L :=
  hW.toRealWindow.norm_ft_le z

lemma norm_vHat_mul_sq_le (z : ℂ) :
    ‖vHat v z‖ * ‖z‖ ^ 2 ≤ Real.exp (|z.im| * (L / 2)) * ∫ u, |deriv (deriv v) u| :=
  hW.toRealWindow.norm_ft_mul_sq_le z

lemma norm_vHat_sub_I_mul_le (r y : ℝ) (hy : |y| ≤ 1 / 2) (hz : (r : ℂ) - I * y ≠ 0) :
    ‖vHat v (r - I * y)‖
      ≤ Real.exp (L / 4) * (∫ u, |deriv (deriv v) u|) / ‖(r : ℂ) - I * y‖ ^ 2 :=
  hW.toRealWindow.norm_ft_sub_I_mul_le r y hy hz

lemma abs_vHatR_le_L (r : ℝ) : |vHatR v r| ≤ L := hW.toRealWindow.abs_ftR_le_L r
lemma abs_vHatR_mul_abs_le (r : ℝ) : |vHatR v r| * |r| ≤ 2 := hW.toRealWindow.abs_ftR_mul_abs_le r
lemma abs_vHatR_mul_sq_le (r : ℝ) : |vHatR v r| * r ^ 2 ≤ c / w := hW.toRealWindow.abs_ftR_mul_sq_le r

lemma abs_VPhiR_le_L (r : ℝ) : |VPhiR v r| ≤ L := hW.sqToRealWindow.abs_ftR_le_L r
lemma abs_VPhiR_mul_abs_le (r : ℝ) : |VPhiR v r| * |r| ≤ 2 := hW.sqToRealWindow.abs_ftR_mul_abs_le r
lemma abs_VPhiR_mul_sq_le (r : ℝ) : |VPhiR v r| * r ^ 2 ≤ c / w := hW.sqToRealWindow.abs_ftR_mul_sq_le r

/-- `|v̂| ≤ ψ_c` in the majorant spelling `psiA c p` (for any `p` with `p.L = L`, `p.w = w`). -/
lemma abs_vHatR_le_psiA (p : PrimeSide.Setting) (hL : p.L = L) (hw : p.w = w) (r : ℝ) :
    |vHatR v r| ≤ PrimeSide.psiA c p r := hW.toRealWindow.abs_ftR_le_psiA p hL hw r

lemma abs_VPhiR_le_psiA (p : PrimeSide.Setting) (hL : p.L = L) (hw : p.w = w) (r : ℝ) :
    |VPhiR v r| ≤ PrimeSide.psiA c p r := hW.sqToRealWindow.abs_ftR_le_psiA p hL hw r

end Bounds

/-! ## Real / even / continuous; values at 0; `v̂² = Â_v`, `V² = ĝ_v`; inversion; Plancherel -/

section Fourier
variable (hW : AdmWindow v L w c)
include hW

omit hW in
lemma vHat_ofReal (heven : ∀ u, v (-u) = v u) (r : ℝ) : vHat v r = (vHatR v r : ℂ) :=
  Taper.paperFT_ofReal_eq_re (v := v) heven r

lemma vHat_ofReal' (r : ℝ) : vHat v r = (vHatR v r : ℂ) := hW.toRealWindow.ft_ofReal r
lemma VPhi_ofReal (r : ℝ) : VPhi v r = (VPhiR v r : ℂ) := hW.sqToRealWindow.ft_ofReal r

lemma vHatR_even (r : ℝ) : vHatR v (-r) = vHatR v r := hW.toRealWindow.ftR_even r
lemma VPhiR_even (r : ℝ) : VPhiR v (-r) = VPhiR v r := hW.sqToRealWindow.ftR_even r

lemma vHatR_continuous : Continuous (vHatR v) := hW.toRealWindow.ftR_continuous
lemma VPhiR_continuous : Continuous (VPhiR v) := hW.sqToRealWindow.ftR_continuous
lemma VPhiR_contDiff_one : ContDiff ℝ 1 (VPhiR v) := hW.sqToRealWindow.ftR_contDiff_one

lemma VPhiR_zero : VPhiR v 0 = av v L * L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [VPhiR, VPhi, Complex.ofReal_zero, Taper.paperFT_ofReal_zero, Complex.ofReal_re, av,
    mul_comm, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]

lemma gv_zero : gv v 0 = bv v L * L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [gv, Params.autocorr, bv, mul_comm, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]
  congr 1; funext u; rw [add_zero]; ring

lemma Av_zero : Av v 0 = av v L * L := by
  have hL : L ≠ 0 := hW.L_pos.ne'
  rw [Av, Params.autocorr, av, mul_comm, ← mul_assoc, mul_inv_cancel₀ hL, one_mul]
  congr 1; funext u; rw [add_zero, sq]

/-- `v̂² = (A_v)^` on ℝ. -/
lemma vHatR_sq_eq (r : ℝ) : ((vHatR v r) ^ 2 : ℂ) = paperFT (fun u => (Av v u : ℂ)) r :=
  hW.toRealWindow.ftR_sq_eq r

/-- `V² = (g_v)^` on ℝ. -/
lemma VPhiR_sq_eq (r : ℝ) : ((VPhiR v r) ^ 2 : ℂ) = paperFT (fun u => (gv v u : ℂ)) r :=
  hW.sqToRealWindow.ftR_sq_eq r

lemma integrable_vHatR_sq : Integrable (fun r => vHatR v r ^ 2) := hW.toRealWindow.integrable_ftR_sq
lemma integrable_vHatR_sq_mul_abs : Integrable (fun r => vHatR v r ^ 2 * |r|) := hW.toRealWindow.integrable_ftR_sq_mul_abs
lemma integrable_VPhiR_sq : Integrable (fun x => VPhiR v x ^ 2) := hW.sqToRealWindow.integrable_ftR_sq
lemma integrable_VPhiR_sq_mul_abs : Integrable (fun x => VPhiR v x ^ 2 * |x|) := hW.sqToRealWindow.integrable_ftR_sq_mul_abs

/-! #### the autocorrelations -/

set_option linter.unusedSectionVars false in
lemma integrable_mul_shift (y : ℝ) : Integrable fun u => v u * v (u + y) := by
  have hc := hW.continuous
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  exact HasCompactSupport.intro (K := Icc (-(L / 2)) (L / 2)) isCompact_Icc fun u hu => by
    rw [hW.eq_zero_of_not_mem hu, zero_mul]

set_option linter.unusedSectionVars false in
lemma gv_nonneg (y : ℝ) : 0 ≤ gv v y :=
  integral_nonneg fun _u => mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma gv_le_Av (y : ℝ) : gv v y ≤ Av v y := by
  unfold gv Av Params.autocorr
  refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (hW.integrable_mul_shift y) (ae_of_all _ fun u => ?_)
  exact mul_le_mul (hW.sq_le_self _) (hW.sq_le_self _) (sq_nonneg _) (hW.nonneg _)

lemma Av_le (y : ℝ) : Av v y ≤ max (L - |y|) 0 := by
  have h := Taper.autocorr_le_of_support v (M := L / 2) hW.nonneg hW.le_one hW.support y
  rwa [show 2 * (L / 2) = L by ring] at h

lemma gv_eq_zero {y : ℝ} (hy : L ≤ |y|) : gv v y = 0 :=
  Taper.autocorr_eq_zero_of_support (fun u => v u ^ 2) (M := L / 2) hW.sq_eq_zero (by linarith)

lemma gv_continuous : Continuous (gv v) :=
  Taper.autocorr_continuous_of_support (fun u => v u ^ 2) (M := L / 2) hW.sq_continuous hW.sq_eq_zero

/-! #### inversion (cosine form) and Plancherel -/

lemma integral_vHatR_sq_mul_cos (y : ℝ) :
    ∫ r, vHatR v r ^ 2 * Real.cos (r * y) = 2 * π * Av v y :=
  hW.toRealWindow.integral_ftR_sq_mul_cos y

lemma integral_VPhiR_sq_mul_cos (y : ℝ) :
    ∫ x, VPhiR v x ^ 2 * Real.cos (x * y) = 2 * π * gv v y :=
  hW.sqToRealWindow.integral_ftR_sq_mul_cos y

lemma integral_vHatR_sq : ∫ r, vHatR v r ^ 2 = 2 * π * av v L * L := by
  have h : ∫ r, vHatR v r ^ 2 = 2 * π * Av v 0 := hW.toRealWindow.integral_ftR_sq
  rw [h, hW.Av_zero]; ring

lemma integral_VPhiR_sq : ∫ r, VPhiR v r ^ 2 = 2 * π * bv v L * L := by
  have h : ∫ r, VPhiR v r ^ 2 = 2 * π * gv v 0 := hW.sqToRealWindow.integral_ftR_sq
  rw [h, hW.gv_zero]; ring

end Fourier

/-! ## [lem:poisson] for the window -/

section Poisson
variable (hW : AdmWindow v L w c)
include hW

lemma vHat_decay : ∃ C, ∀ s : ℝ, ‖paperFT (fun u => (v u : ℂ)) s‖ * (1 + s ^ 2) ≤ C := by
  refine ⟨L + ∫ u, |deriv (deriv v) u|, fun s => ?_⟩
  have h0 := hW.norm_vHat_le s
  have h2 := hW.norm_vHat_mul_sq_le s
  simp only [ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul, norm_real,
    Real.norm_eq_abs, sq_abs] at h0 h2
  unfold vHat at h0 h2
  linarith

/-- `Σ_{k∈ℤ} v̂(τ−τ_k) v̂(τ'−τ_k) = L · V(τ−τ')`, `τ_k = T + k·2π/L`. -/
theorem hasSum_vHatR_mul (T τ τ' : ℝ) :
    HasSum (fun k : ℤ => vHatR v (τ - (T + k * (2 * π / L))) * vHatR v (τ' - (T + k * (2 * π / L))))
      (L * VPhiR v (τ - τ')) := by
  have h := Poisson.hasSum_paperFT_mul_paperFT hW.L_pos hW.continuous hW.support hW.even
    hW.vHat_decay T τ τ'
  convert Complex.reCLM.hasSum h using 1
  · funext k
    simp only [Complex.reCLM_apply]
    rw [show paperFT (fun u => (v u : ℂ)) = vHat v from rfl, hW.vHat_ofReal', hW.vHat_ofReal']
    norm_cast
  · simp only [Complex.reCLM_apply]
    rw [show paperFT (fun u => (((v u) ^ 2 : ℝ) : ℂ)) = VPhi v from rfl, hW.VPhi_ofReal]
    norm_cast

end Poisson

/-! ## [eq:abdef] without the flat top: `0 ≤ b ≤ a ≤ 1` -/

section AB
variable (hW : AdmWindow v L w c)
include hW

lemma bv_le_av : bv v L ≤ av v L := by
  unfold bv av
  have hmono : ∫ u : ℝ, v u ^ 4 ≤ ∫ u : ℝ, v u ^ 2 := by
    refine integral_mono (hW.integrable_pow (by norm_num)) (hW.integrable_pow (by norm_num)) fun u => ?_
    have hp2 : v u ^ 2 ≤ 1 := pow_le_one₀ (hW.nonneg u) (hW.le_one u)
    nlinarith [mul_le_mul_of_nonneg_left hp2 (sq_nonneg (v u))]
  exact mul_le_mul_of_nonneg_left hmono (by have := hW.L_pos; positivity)

lemma av_le_one : av v L ≤ 1 := by
  unfold av
  calc L⁻¹ * ∫ u : ℝ, v u ^ 2 ≤ L⁻¹ * L :=
        mul_le_mul_of_nonneg_left hW.integral_sq_le (by have := hW.L_pos; positivity)
    _ = 1 := inv_mul_cancel₀ hW.L_pos.ne'

end AB

end AdmWindow

end Zeta23

end
