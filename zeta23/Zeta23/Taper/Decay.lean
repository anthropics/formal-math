/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23 — Taper/Decay.lean.  Two sections, `GBounds` and `Psi`.
Names and statements here are used by the umbrella Zeta23/Taper.lean (and the Params layer)
and by downstream files.
Canonical text: the paper, §2.2 [subsec:family].  See Zeta23/Taper.lean header for conventions:
generic parameters (ϱ : ℝ → ℝ) (L w : ℝ); paper's side condition is 1 ≤ w ≤ L/8 [eq:wrange];
each lemma carries the minimal hypothesis it needs.
-/
import Mathlib
import Zeta23.Taper.Norms
import Zeta23.Taper.Strip
import Zeta23.Taper.PsiC

open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform

namespace Zeta23

namespace Taper

/-! ### [eq:gbounds]: "`(L − 2w − |y|)₊ ≤ g(y) ≤ A_φ(y) ≤ (L − |y|)₊`" -/

section GBounds

variable {ϱ : ℝ → ℝ} {L w : ℝ}

/-! Helpers on the autocorrelation `(v ⋆ v)(y) := ∫ v(u) v(u+y) du` [eq:PhigA] of a real function:
the interval-overlap length `|[−M,M] ∩ ([−M,M] − y)| = (2M − |y|)₊`, the two comparison bounds,
vanishing for `|y| ≥ 2M`, and continuity in `y` (parametric integral over the compact support). -/

/-- `|[−M, M] ∩ ([−M, M] − y)| = max (2M − |y|) 0`. -/
theorem volume_Icc_inter_shift (M y : ℝ) :
    (volume (Icc (-M) M ∩ Icc (-M - y) (M - y))).toReal = max (2 * M - |y|) 0 := by
  rw [Icc_inter_Icc, Real.volume_Icc, ENNReal.toReal_ofReal']
  congr 1
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h, max_eq_left (by linarith), min_eq_right (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_right (by linarith), min_eq_left (by linarith)]; ring

theorem integrable_indicator_Icc_inter (M y : ℝ) :
    Integrable ((Icc (-M) M ∩ Icc (-M - y) (M - y)).indicator (1 : ℝ → ℝ)) := by
  rw [Icc_inter_Icc]
  exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((integrableOn_const_iff).mpr (Or.inr (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)))

/-- Upper comparison: `0 ≤ v ≤ 1` and `v = 0` off `(−M, M)` ⟹ `(v⋆v)(y) ≤ (2M − |y|)₊`. -/
theorem autocorr_le_of_support (v : ℝ → ℝ) {M : ℝ} (h0 : ∀ u, 0 ≤ v u) (h1 : ∀ u, v u ≤ 1)
    (hz : ∀ u, M ≤ |u| → v u = 0) (y : ℝ) :
    Params.autocorr v y ≤ max (2 * M - |y|) 0 := by
  set S := Icc (-M) M ∩ Icc (-M - y) (M - y)
  have hle : ∀ u, v u * v (u + y) ≤ S.indicator 1 u := fun u => by
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, Pi.one_apply]; exact mul_le_one₀ (h1 u) (h0 _) (h1 _)
    · rw [indicator_of_notMem hu]
      simp only [S, mem_inter_iff, not_and_or] at hu
      rcases hu with hu | hu
      · rw [hz u (not_le.mp fun h => hu (abs_le.mp h)).le, zero_mul]
      · rw [hz (u + y) (not_le.mp fun h => hu ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩).le, mul_zero]
  exact (integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (h0 _) (h0 _))
    (integrable_indicator_Icc_inter M y) (ae_of_all _ hle)).trans_eq
    ((integral_indicator_one (measurableSet_Icc.inter measurableSet_Icc)).trans (volume_Icc_inter_shift M y))

/-- Lower comparison: `0 ≤ v`, `v = 1` on `[−M, M]`, integrand integrable ⟹ `(2M − |y|)₊ ≤ (v⋆v)(y)`. -/
theorem le_autocorr_of_plateau (v : ℝ → ℝ) {M : ℝ} (h0 : ∀ u, 0 ≤ v u)
    (hp : ∀ u, |u| ≤ M → v u = 1) {y : ℝ} (hint : Integrable fun u => v u * v (u + y)) :
    max (2 * M - |y|) 0 ≤ Params.autocorr v y := by
  set S := Icc (-M) M ∩ Icc (-M - y) (M - y)
  have hle : ∀ u, S.indicator 1 u ≤ v u * v (u + y) := fun u => by
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, Pi.one_apply, hp u (abs_le.mpr hu.1),
        hp (u + y) (abs_le.mpr ⟨by linarith [hu.2.1], by linarith [hu.2.2]⟩), mul_one]
    · rw [indicator_of_notMem hu]; exact mul_nonneg (h0 _) (h0 _)
  exact ((volume_Icc_inter_shift M y).symm.trans
    (integral_indicator_one (measurableSet_Icc.inter measurableSet_Icc)).symm).trans_le
    (integral_mono_of_nonneg (ae_of_all _ fun u => Set.indicator_nonneg (fun _ _ => zero_le_one) u)
      hint (ae_of_all _ hle))

/-- `v = 0` off `(−M, M)` and `|y| ≥ 2M` ⟹ `(v⋆v)(y) = 0` (the supports of `v` and `v(·+y)` are disjoint). -/
theorem autocorr_eq_zero_of_support (v : ℝ → ℝ) {M : ℝ} (hz : ∀ u, M ≤ |u| → v u = 0) {y : ℝ}
    (hy : 2 * M ≤ |y|) : Params.autocorr v y = 0 := by
  rw [Params.autocorr, show (fun u => v u * v (u + y)) = fun _ => 0 from funext fun u => by
    by_cases hu : M ≤ |u|
    · rw [hz u hu, zero_mul]
    · have h := abs_sub_abs_le_abs_sub y (-u)
      rw [abs_neg, sub_neg_eq_add, add_comm] at h
      rw [hz (u + y) (by linarith [not_le.mp hu]), mul_zero], integral_zero]

/-- Continuity of `y ↦ (v⋆v)(y)` for continuous `v` vanishing off `(−M, M)`. -/
theorem autocorr_continuous_of_support (v : ℝ → ℝ) {M : ℝ} (hc : Continuous v)
    (hz : ∀ u, M ≤ |u| → v u = 0) : Continuous (Params.autocorr v) := by
  rw [show Params.autocorr v = fun y => ∫ u in Icc (-M) M, v u * v (u + y) from funext fun y =>
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      rw [hz u (not_le.mp fun h => hu (abs_le.mp h)).le, zero_mul]).symm]
  exact continuous_parametric_integral_of_continuous
    (by fun_prop : Continuous (fun p : ℝ × ℝ => v p.2 * v (p.2 + p.1))) isCompact_Icc

/-! The taper instances: `A_φ = φ ⋆ φ` (support `[−L/2, L/2]`, `0 ≤ φ ≤ 1`) and `g = φ² ⋆ φ²`
(plateau `φ² = 1` on `[−L/2+w, L/2−w]`). -/

theorem phi_sq_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) (u : ℝ) (hu : L / 2 ≤ |u|) :
    phi ϱ L w u ^ 2 = 0 := by
  rw [phi_eq_zero hϱ hw hu, zero_pow two_ne_zero]

private lemma integrable_mul_shift_of_support {v : ℝ → ℝ} {M : ℝ} (hc : Continuous v)
    (hz : ∀ u, M ≤ |u| → v u = 0) (y : ℝ) : Integrable fun u => v u * v (u + y) :=
  Continuous.integrable_of_hasCompactSupport (by fun_prop)
    (HasCompactSupport.intro (K := Icc (-M) M) isCompact_Icc fun u hu => by
      rw [hz u (not_le.mp fun h => hu (abs_le.mp h)).le, zero_mul])

section TaperG
variable (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L)
include hϱ hw hwL

theorem integrable_phi_mul_shift (y : ℝ) : Integrable fun u => phi ϱ L w u * phi ϱ L w (u + y) :=
  integrable_mul_shift_of_support (phi_continuous hϱ hw hwL) (fun _ hu => phi_eq_zero hϱ hw hu) y

theorem integrable_phi_sq_mul_shift (y : ℝ) :
    Integrable fun u => phi ϱ L w u ^ 2 * phi ϱ L w (u + y) ^ 2 :=
  integrable_mul_shift_of_support ((phi_continuous hϱ hw hwL).pow 2)
    (fun u hu => phi_sq_eq_zero hϱ hw u hu) y

theorem g_ge (y : ℝ) : max (L - 2 * w - |y|) 0 ≤ g ϱ L w y := by
  simpa [g, show 2 * (L / 2 - w) = L - 2 * w by ring] using
    le_autocorr_of_plateau (fun u => phi ϱ L w u ^ 2) (M := L / 2 - w)
      (fun _ => sq_nonneg _) (fun u hu => by rw [phi_eq_one hϱ hw hu, one_pow])
      (integrable_phi_sq_mul_shift hϱ hw hwL y)

theorem g_le_Aphi (y : ℝ) : g ϱ L w y ≤ Aphi ϱ L w y := by
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (integrable_phi_mul_shift hϱ hw hwL y) (ae_of_all _ fun u => ?_)
  have h0 := phi_nonneg (L := L) (w := w) hϱ
  have h1 := phi_le_one (L := L) (w := w) hϱ
  exact mul_le_mul (pow_le_of_le_one (h0 _) (h1 _) two_ne_zero)
    (pow_le_of_le_one (h0 _) (h1 _) two_ne_zero) (sq_nonneg _) (h0 _)

theorem Aphi_le (y : ℝ) : Aphi ϱ L w y ≤ max (L - |y|) 0 := by
  simpa [Aphi, show 2 * (L / 2) = L by ring] using
    autocorr_le_of_support (phi ϱ L w) (M := L / 2) (phi_nonneg hϱ) (phi_le_one hϱ)
      (fun _ hu => phi_eq_zero hϱ hw hu) y

theorem g_continuous : Continuous (g ϱ L w) :=
  autocorr_continuous_of_support (fun u => phi ϱ L w u ^ 2) (M := L / 2) ((phi_continuous hϱ hw hwL).pow 2)
    (fun u hu => phi_sq_eq_zero hϱ hw u hu)

end TaperG

end GBounds

/-! ### [eq:psidef]: "`max(|φ̂(r)|, |Φ(r)|) ≤ ψ(r) := min(L, 2/|r|, c_ϱ/(w r²))`"
We give the three bounds separately (division-free) and then the `ψ` form. -/

section Psi 
variable {ϱ : ℝ → ℝ} {L w : ℝ}

/-! #### Helpers: first-order [eq:hfbound], and the ℂ-valued φ² -/

/-- [eq:hfbound], first order (one integration by parts): supp f ⊆ [−Λ, Λ], f ∈ C_c¹ ⇒
‖h_f(z)‖ · ‖z‖ ≤ e^{|Im z| Λ} ‖f'‖₁. (Companion of Zeta23.norm_paperFT_mul_sq_le.) -/
theorem norm_paperFT_mul_le {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) (z : ℂ) :
    ‖paperFT f z‖ * ‖z‖ ≤ Real.exp (|z.im| * Λ) * ∫ u, ‖deriv f u‖ := by
  have hcs := hasCompactSupport_of_support_subset_abs hsupp
  have h := norm_paperFT_le ((hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcs.deriv)
    (fun u hu => abs_le.mpr (tsupport_subset_of_support_subset_abs hsupp
      (support_deriv_subset (Function.mem_support.mpr hu)))) z
  rwa [paperFT_deriv hf hcs, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul, mul_comm] at h

/-- The ℂ-valued φ² used in Φ := (φ²)^ is C² with support in [−L/2, L/2]. -/
theorem phiSqC_contDiff (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ContDiff ℝ 2 (fun u => (((phi ϱ L w u) ^ 2 : ℝ) : ℂ)) :=
  ofRealCLM.contDiff.comp (((phi_contDiff hϱ hw hwL).of_le (by norm_num)).pow 2)

theorem phiSqC_support (hϱ : TaperProfile ϱ) (hw : 0 < w) (u : ℝ)
    (hu : (((phi ϱ L w u) ^ 2 : ℝ) : ℂ) ≠ 0) : |u| ≤ L / 2 := by
  by_contra h; exact hu (by simp [phi_eq_zero hϱ hw (not_le.mp h).le])

theorem deriv_phiSqC (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    deriv (fun u => (((phi ϱ L w u) ^ 2 : ℝ) : ℂ))
      = fun u => ((deriv (fun u => phi ϱ L w u ^ 2) u : ℝ) : ℂ) :=
  deriv_ofReal_comp (((phi_contDiff hϱ hw hwL).differentiable (by norm_num)).pow 2)

theorem deriv_deriv_phiSqC (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    deriv (deriv (fun u => (((phi ϱ L w u) ^ 2 : ℝ) : ℂ)))
      = fun u => ((deriv (deriv (fun u => phi ϱ L w u ^ 2)) u : ℝ) : ℂ) := by
  rw [deriv_phiSqC hϱ hw hwL]
  exact deriv_ofReal_comp
    (((((phi_contDiff hϱ hw hwL).of_le (by norm_num)).pow 2).deriv' (n := 1)).differentiable (by norm_num))

/-- ∫ φ² ≤ L. -/
theorem integral_phi_sq_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, (phi ϱ L w u) ^ 2 ≤ L :=
  (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) (phi_integrable hϱ hw hwL)
    (Eventually.of_forall fun u => by
      nlinarith [phi_nonneg hϱ (L := L) (w := w) u, phi_le_one hϱ (L := L) (w := w) u])).trans
    (integral_phi_le hϱ hw hwL)

theorem abs_phiHatR_le_norm (r : ℝ) : |phiHatR ϱ L w r| ≤ ‖phiHat ϱ L w r‖ := Complex.abs_re_le_norm _

theorem abs_PhiR_le_norm (r : ℝ) : |PhiR ϱ L w r| ≤ ‖Phi ϱ L w r‖ := Complex.abs_re_le_norm _

theorem abs_phiHatR_le_L (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |phiHatR ϱ L w r| ≤ L :=
  (abs_phiHatR_le_norm r).trans (by simpa using norm_phiHat_le hϱ hw hwL (r : ℂ))

private lemma abs_re_paperFT_mul_le {f : ℝ → ℂ} {Λ : ℝ} (hf : ContDiff ℝ 1 f)
    (hsupp : ∀ u, f u ≠ 0 → |u| ≤ Λ) (r : ℝ) :
    |(paperFT f r).re| * |r| ≤ ∫ u, ‖deriv f u‖ :=
  (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm _) (abs_nonneg r)).trans
    (by simpa using norm_paperFT_mul_le hf hsupp (r : ℂ))

theorem abs_phiHatR_mul_abs_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |phiHatR ϱ L w r| * |r| ≤ 2 := by
  have h := abs_re_paperFT_mul_le ((phiC_contDiff hϱ hw hwL).of_le (by norm_num))
    (phiC_support hϱ hw) r
  rw [deriv_ofReal_comp ((phi_contDiff hϱ hw hwL).differentiable (by norm_num))] at h
  simpa only [phiHatR, phiHat, Complex.norm_real, Real.norm_eq_abs, integral_abs_deriv_phi hϱ hw hwL] using h

theorem abs_phiHatR_mul_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |phiHatR ϱ L w r| * r ^ 2 ≤ cRho ϱ / w := by
  have hw0 : 0 < w := by linarith
  exact ((mul_le_mul_of_nonneg_right (abs_phiHatR_le_norm r) (sq_nonneg r)).trans
    (by simpa [sq_abs] using norm_phiHat_mul_sq_le hϱ hw0 hwL (r : ℂ))).trans
    ((C1_eq hϱ hw0 hwL).trans_le (div_le_div_of_nonneg_right (two_mul_l1Deriv2_le_cRho hϱ) hw0.le))

private lemma phiSqC_integrable (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Integrable (fun u => (((phi ϱ L w u) ^ 2 : ℝ) : ℂ)) :=
  (phiSqC_contDiff hϱ hw hwL).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_of_support_subset_abs (phiSqC_support hϱ hw))

theorem abs_PhiR_le_L (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |PhiR ϱ L w r| ≤ L :=
  ((abs_PhiR_le_norm r).trans (by
    simpa [Phi, abs_pow, sq_abs] using norm_paperFT_le (phiSqC_integrable hϱ hw hwL)
      (phiSqC_support hϱ hw) (r : ℂ))).trans (integral_phi_sq_le hϱ hw hwL)

theorem abs_PhiR_mul_abs_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |PhiR ϱ L w r| * |r| ≤ 2 := by
  have h := abs_re_paperFT_mul_le ((phiSqC_contDiff hϱ hw hwL).of_le (by norm_num))
    (phiSqC_support hϱ hw) r
  rw [deriv_phiSqC hϱ hw hwL] at h
  simpa only [PhiR, Phi, Complex.norm_real, Real.norm_eq_abs, integral_abs_deriv_phi_sq hϱ hw hwL] using h

theorem abs_PhiR_mul_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |PhiR ϱ L w r| * r ^ 2 ≤ cRho ϱ / w := by
  have hw0 : 0 < w := by linarith
  have h := norm_paperFT_mul_sq_le (phiSqC_contDiff hϱ hw0 hwL) (phiSqC_support hϱ hw0) (r : ℂ)
  rw [deriv_deriv_phiSqC hϱ hw0 hwL] at h
  exact ((mul_le_mul_of_nonneg_right (abs_PhiR_le_norm r) (sq_nonneg r)).trans
    (by simpa [Phi, sq_abs] using h)).trans (integral_abs_deriv2_phi_sq_le hϱ hw hwL)

/-- [eq:psidef] abstractly: the three bounds `|F| ≤ L`, `|F|·|r| ≤ 2`, `|F|·r² ≤ c_ϱ/w` give `|F| ≤ ψ`. -/
theorem abs_le_psi_of_bounds (hw : 0 < w) {F : ℝ → ℝ} (h0 : ∀ r, |F r| ≤ L)
    (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ cRho ϱ / w) (r : ℝ) :
    |F r| ≤ psi ϱ L w r := by
  unfold psi; split_ifs with hr
  · exact h0 r
  · exact le_min (h0 r) (le_min ((le_div_iff₀ (abs_pos.mpr hr)).mpr (h1 r))
      (by rw [le_div_iff₀ (by positivity), show w * r ^ 2 = r ^ 2 * w by ring, ← mul_assoc,
        ← le_div_iff₀ hw]; exact h2 r))

theorem abs_phiHatR_le_psi (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |phiHatR ϱ L w r| ≤ psi ϱ L w r :=
  abs_le_psi_of_bounds (by linarith) (abs_phiHatR_le_L hϱ (by linarith) hwL)
    (abs_phiHatR_mul_abs_le hϱ (by linarith) hwL) (abs_phiHatR_mul_sq_le hϱ hw hwL) r

theorem abs_PhiR_le_psi (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |PhiR ϱ L w r| ≤ psi ϱ L w r :=
  abs_le_psi_of_bounds (by linarith) (abs_PhiR_le_L hϱ (by linarith) hwL)
    (abs_PhiR_mul_abs_le hϱ (by linarith) hwL) (abs_PhiR_mul_sq_le hϱ hw hwL) r

theorem continuous_paperFT_ofReal {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (fun r : ℝ => paperFT f r) :=
  continuous_of_dominated (bound := fun u => ‖f u‖)
    (fun _ => hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (fun _ => Eventually.of_forall fun _ => by rw [norm_mul, norm_cexp_I_mul]; simp)
    hf.norm (Eventually.of_forall fun _ => by fun_prop)

theorem continuous_phiHatR_aux (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Continuous (phiHatR ϱ L w) :=
  Complex.continuous_re.comp (continuous_paperFT_ofReal (phi_integrable hϱ hw hwL).ofReal)

theorem continuous_PhiR_aux (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Continuous (PhiR ϱ L w) :=
  Complex.continuous_re.comp (continuous_paperFT_ofReal (phiSqC_integrable hϱ hw hwL))

private lemma cRho_div_nonneg (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) : 0 ≤ cRho ϱ / w :=
  div_nonneg (le_trans (by norm_num) (four_le_cRho hϱ)) (by linarith)

section PsiBounds
variable (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L)
include hϱ hw hwL

theorem integral_psi_Ioi_le :
    ∫ r in Ioi (0:ℝ), psi ϱ L w r ≤ 4 + 2 * Real.log (cRho ϱ * L / (4 * w)) :=
  PsiC.integral_psi_Ioi_le (four_le_cRho hϱ) hw hwL

theorem integral_psi_sq_le : ∫ r, psi ϱ L w r ^ 2 ≤ 8 * L :=
  PsiC.integral_psi_sq_le (four_le_cRho hϱ) hw hwL

theorem psi_integrable : Integrable (psi ϱ L w) := PsiC.psi_integrable (four_le_cRho hϱ) hw hwL

theorem psi_sq_integrable : Integrable (fun r => psi ϱ L w r ^ 2) :=
  PsiC.psi_sq_integrable (four_le_cRho hϱ) hw hwL

/-- Consequence packaged for [prop:trace]/[prop:mumu]: ∫ φ̂(r)² |r| dr ≤ 8 + 8 log(c_ϱ L/4w). -/
theorem integral_phiHatR_sq_mul_abs_le :
    ∫ r, phiHatR ϱ L w r ^ 2 * |r| ≤ 8 + 8 * Real.log (cRho ϱ * L / (4 * w)) :=
  PsiC.integral_sq_mul_abs_le_of_le_psi (four_le_cRho hϱ) hw hwL
    (fun r => abs_phiHatR_le_psi hϱ hw (by linarith) r)

theorem integral_PhiR_sq_mul_abs_le :
    ∫ x, PhiR ϱ L w x ^ 2 * |x| ≤ 8 + 8 * Real.log (cRho ϱ * L / (4 * w)) :=
  PsiC.integral_sq_mul_abs_le_of_le_psi (four_le_cRho hϱ) hw hwL
    (fun r => abs_PhiR_le_psi hϱ hw (by linarith) r)

/-- Used for [prop:trace] (μ/Π tails): `φ̂(r)² r²` is integrable … -/
theorem integrable_phiHatR_sq_mul_sq : Integrable (fun r => phiHatR ϱ L w r ^ 2 * r ^ 2) :=
  PsiC.integrable_sq_mul_sq_of_bounds (continuous_phiHatR_aux hϱ (by linarith) (by linarith))
    (cRho_div_nonneg hϱ hw) (abs_phiHatR_mul_abs_le hϱ (by linarith) (by linarith))
    (abs_phiHatR_mul_sq_le hϱ hw (by linarith))

/-- … and `∫ φ̂(r)² r² dr ≤ 8 + 2 (c_ϱ/w)²` (from [eq:psidef]: `φ̂² r² ≤ 4` on `|r| ≤ 1`,
`≤ (c_ϱ/w)² r⁻²` on `|r| > 1`). -/
theorem integral_phiHatR_sq_mul_sq_le :
    ∫ r, phiHatR ϱ L w r ^ 2 * r ^ 2 ≤ 8 + 2 * (cRho ϱ / w) ^ 2 :=
  PsiC.integral_sq_mul_sq_le_of_bounds (cRho_div_nonneg hϱ hw)
    (abs_phiHatR_mul_abs_le hϱ (by linarith) (by linarith))
    (abs_phiHatR_mul_sq_le hϱ hw (by linarith))

/-- Φ analogue (used for [prop:mumu]): `Φ(x)² x²` integrable … -/
theorem integrable_PhiR_sq_mul_sq : Integrable (fun x => PhiR ϱ L w x ^ 2 * x ^ 2) :=
  PsiC.integrable_sq_mul_sq_of_bounds (continuous_PhiR_aux hϱ (by linarith) (by linarith))
    (cRho_div_nonneg hϱ hw) (abs_PhiR_mul_abs_le hϱ (by linarith) (by linarith))
    (abs_PhiR_mul_sq_le hϱ hw (by linarith))

/-- … and `∫ Φ(x)² x² dx ≤ 8 + 2 (c_ϱ/w)²` (same ψ route as for φ̂). -/
theorem integral_PhiR_sq_mul_sq_le :
    ∫ x, PhiR ϱ L w x ^ 2 * x ^ 2 ≤ 8 + 2 * (cRho ϱ / w) ^ 2 :=
  PsiC.integral_sq_mul_sq_le_of_bounds (cRho_div_nonneg hϱ hw)
    (abs_PhiR_mul_abs_le hϱ (by linarith) (by linarith))
    (abs_PhiR_mul_sq_le hϱ hw (by linarith))

end PsiBounds

end Psi


end Taper

end Zeta23
