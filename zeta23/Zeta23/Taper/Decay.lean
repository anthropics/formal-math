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
evenness (translation invariance of Lebesgue measure), the interval-overlap length
`|[−M,M] ∩ ([−M,M] − y)| = (2M − |y|)₊`, the two comparison bounds, vanishing for `|y| ≥ 2M`,
and continuity in `y` (parametric integral over the compact support). -/

theorem autocorr_even' (v : ℝ → ℝ) (y : ℝ) : Params.autocorr v (-y) = Params.autocorr v y := by
  unfold Params.autocorr
  rw [← integral_add_right_eq_self (fun u => v u * v (u + -y)) y]
  congr 1
  funext u
  rw [show u + y + -y = u by ring, mul_comm]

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
  unfold Params.autocorr
  set S := Icc (-M) M ∩ Icc (-M - y) (M - y) with hS
  have hSm : MeasurableSet S := measurableSet_Icc.inter measurableSet_Icc
  have hle : ∀ u, v u * v (u + y) ≤ S.indicator 1 u := by
    intro u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, Pi.one_apply]
      exact mul_le_one₀ (h1 u) (h0 _) (h1 _)
    · rw [indicator_of_notMem hu]
      simp only [hS, mem_inter_iff, mem_Icc, not_and_or, not_le] at hu
      rcases hu with (hu | hu) | (hu | hu)
      · rw [hz u (by linarith [neg_le_abs u]), zero_mul]
      · rw [hz u (by linarith [le_abs_self u]), zero_mul]
      · rw [hz (u + y) (by linarith [neg_le_abs (u + y)]), mul_zero]
      · rw [hz (u + y) (by linarith [le_abs_self (u + y)]), mul_zero]
  calc ∫ u, v u * v (u + y) ≤ ∫ u, S.indicator 1 u :=
        integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (h0 _) (h0 _))
          (integrable_indicator_Icc_inter M y) (ae_of_all _ hle)
    _ = (volume S).toReal := integral_indicator_one hSm
    _ = max (2 * M - |y|) 0 := volume_Icc_inter_shift M y

/-- Lower comparison: `0 ≤ v`, `v = 1` on `[−M, M]`, integrand integrable ⟹ `(2M − |y|)₊ ≤ (v⋆v)(y)`. -/
theorem le_autocorr_of_plateau (v : ℝ → ℝ) {M : ℝ} (h0 : ∀ u, 0 ≤ v u)
    (hp : ∀ u, |u| ≤ M → v u = 1) {y : ℝ} (hint : Integrable fun u => v u * v (u + y)) :
    max (2 * M - |y|) 0 ≤ Params.autocorr v y := by
  unfold Params.autocorr
  set S := Icc (-M) M ∩ Icc (-M - y) (M - y) with hS
  have hSm : MeasurableSet S := measurableSet_Icc.inter measurableSet_Icc
  have hle : ∀ u, S.indicator 1 u ≤ v u * v (u + y) := by
    intro u
    by_cases hu : u ∈ S
    · rw [indicator_of_mem hu, Pi.one_apply]
      simp only [hS, mem_inter_iff, mem_Icc] at hu
      rw [hp u (abs_le.mpr ⟨hu.1.1, hu.1.2⟩), hp (u + y) (abs_le.mpr ⟨by linarith, by linarith⟩),
        mul_one]
    · rw [indicator_of_notMem hu]
      exact mul_nonneg (h0 _) (h0 _)
  calc max (2 * M - |y|) 0 = (volume S).toReal := (volume_Icc_inter_shift M y).symm
    _ = ∫ u, S.indicator 1 u := (integral_indicator_one hSm).symm
    _ ≤ ∫ u, v u * v (u + y) :=
        integral_mono_of_nonneg (ae_of_all _ fun u => Set.indicator_nonneg (fun _ _ => zero_le_one) u)
          hint (ae_of_all _ hle)

/-- `v = 0` off `(−M, M)` and `|y| ≥ 2M` ⟹ `(v⋆v)(y) = 0` (the supports of `v` and `v(·+y)` are disjoint). -/
theorem autocorr_eq_zero_of_support (v : ℝ → ℝ) {M : ℝ} (hz : ∀ u, M ≤ |u| → v u = 0) {y : ℝ}
    (hy : 2 * M ≤ |y|) : Params.autocorr v y = 0 := by
  unfold Params.autocorr
  have : (fun u => v u * v (u + y)) = fun _ => 0 := by
    funext u
    by_cases hu : M ≤ |u|
    · rw [hz u hu, zero_mul]
    · rw [hz (u + y) ?_, mul_zero]
      have := abs_sub_abs_le_abs_sub y (-u)
      rw [abs_neg, sub_neg_eq_add, add_comm] at this
      have hu := not_le.mp hu
      linarith
  rw [this, integral_zero]

/-- Continuity of `y ↦ (v⋆v)(y)` for continuous `v` vanishing off `(−M, M)`. -/
theorem autocorr_continuous_of_support (v : ℝ → ℝ) {M : ℝ} (hc : Continuous v)
    (hz : ∀ u, M ≤ |u| → v u = 0) : Continuous (Params.autocorr v) := by
  have : Params.autocorr v = fun y => ∫ u in Icc (-M) M, v u * v (u + y) := by
    funext y
    unfold Params.autocorr
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro u hu
    rw [hz u ?_, zero_mul]
    simp only [mem_Icc, not_and_or, not_le] at hu
    rcases hu with hu | hu
    · linarith [neg_le_abs u]
    · linarith [le_abs_self u]
  rw [this]
  exact continuous_parametric_integral_of_continuous
    (by fun_prop : Continuous (fun p : ℝ × ℝ => v p.2 * v (p.2 + p.1))) isCompact_Icc

/-! The taper instances: `A_φ = φ ⋆ φ` (support `[−L/2, L/2]`, `0 ≤ φ ≤ 1`) and `g = φ² ⋆ φ²`
(plateau `φ² = 1` on `[−L/2+w, L/2−w]`). -/

theorem phi_sq_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) (u : ℝ) (hu : L / 2 ≤ |u|) :
    phi ϱ L w u ^ 2 = 0 := by
  rw [phi_eq_zero hϱ hw hu, zero_pow two_ne_zero]

theorem integrable_phi_mul_shift (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (y : ℝ) :
    Integrable fun u => phi ϱ L w u * phi ϱ L w (u + y) := by
  have hc := phi_continuous hϱ hw hwL
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.intro (K := Icc (-(L / 2)) (L / 2)) isCompact_Icc fun u hu => ?_
  rw [phi_eq_zero hϱ hw ?_, zero_mul]
  simp only [mem_Icc, not_and_or, not_le] at hu
  rcases hu with hu | hu
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]

theorem integrable_phi_sq_mul_shift (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (y : ℝ) :
    Integrable fun u => phi ϱ L w u ^ 2 * phi ϱ L w (u + y) ^ 2 := by
  have hc := phi_continuous hϱ hw hwL
  refine Continuous.integrable_of_hasCompactSupport (by fun_prop) ?_
  refine HasCompactSupport.intro (K := Icc (-(L / 2)) (L / 2)) isCompact_Icc fun u hu => ?_
  rw [phi_sq_eq_zero hϱ hw u ?_, zero_mul]
  simp only [mem_Icc, not_and_or, not_le] at hu
  rcases hu with hu | hu
  · linarith [neg_le_abs u]
  · linarith [le_abs_self u]

/-- "`g` and `A_φ` are even". -/
theorem Aphi_even (y : ℝ) : Aphi ϱ L w (-y) = Aphi ϱ L w y :=
  autocorr_even' _ y

theorem g_even (y : ℝ) : g ϱ L w (-y) = g ϱ L w y :=
  autocorr_even' _ y

theorem g_ge (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (y : ℝ) :
    max (L - 2 * w - |y|) 0 ≤ g ϱ L w y := by
  have h := le_autocorr_of_plateau (fun u => phi ϱ L w u ^ 2) (M := L / 2 - w)
    (fun u => sq_nonneg _) (fun u hu => by rw [phi_eq_one hϱ hw hu, one_pow])
    (integrable_phi_sq_mul_shift hϱ hw hwL y)
  rw [show 2 * (L / 2 - w) = L - 2 * w by ring] at h
  exact h

theorem g_le_Aphi (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (y : ℝ) :
    g ϱ L w y ≤ Aphi ϱ L w y := by
  unfold g Aphi Params.autocorr
  refine integral_mono_of_nonneg (ae_of_all _ fun u => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (integrable_phi_mul_shift hϱ hw hwL y) (ae_of_all _ fun u => ?_)
  have h0 := phi_nonneg (L := L) (w := w) hϱ
  have h1 := phi_le_one (L := L) (w := w) hϱ
  exact mul_le_mul (pow_le_of_le_one (h0 _) (h1 _) two_ne_zero)
    (pow_le_of_le_one (h0 _) (h1 _) two_ne_zero) (sq_nonneg _) (h0 _)

theorem Aphi_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (_hwL : 2 * w ≤ L) (y : ℝ) :
    Aphi ϱ L w y ≤ max (L - |y|) 0 := by
  have h := autocorr_le_of_support (phi ϱ L w) (M := L / 2) (phi_nonneg hϱ) (phi_le_one hϱ)
    (fun u hu => phi_eq_zero hϱ hw hu) y
  rw [show 2 * (L / 2) = L by ring] at h
  exact h

theorem g_nonneg (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (y : ℝ) :
    0 ≤ g ϱ L w y :=
  le_trans (le_max_right _ _) (g_ge hϱ hw hwL y)

theorem Aphi_nonneg (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (y : ℝ) :
    0 ≤ Aphi ϱ L w y :=
  le_trans (g_nonneg hϱ hw hwL y) (g_le_Aphi hϱ hw hwL y)

/-- `g(y) = 0` for `|y| ≥ L` (so `Σ_n a_n² g(log n)` runs over `n ≤ X = e^L` only). -/
theorem g_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) (_hwL : 2 * w ≤ L) {y : ℝ}
    (hy : L ≤ |y|) : g ϱ L w y = 0 :=
  autocorr_eq_zero_of_support (fun u => phi ϱ L w u ^ 2) (M := L / 2)
    (fun u hu => phi_sq_eq_zero hϱ hw u hu) (by linarith)

/-- "(and `A_φ(L) = 0`)" [prop:trace, P-part]; more generally `A_φ(y) = 0` for `|y| ≥ L`. -/
theorem Aphi_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) (_hwL : 2 * w ≤ L) {y : ℝ}
    (hy : L ≤ |y|) : Aphi ϱ L w y = 0 :=
  autocorr_eq_zero_of_support (phi ϱ L w) (M := L / 2) (fun u hu => phi_eq_zero hϱ hw hu)
    (by linarith)

theorem g_continuous (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Continuous (g ϱ L w) :=
  autocorr_continuous_of_support (fun u => phi ϱ L w u ^ 2) (M := L / 2) ((phi_continuous hϱ hw hwL).pow 2)
    (fun u hu => phi_sq_eq_zero hϱ hw u hu)

theorem Aphi_continuous (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Continuous (Aphi ϱ L w) :=
  autocorr_continuous_of_support (phi ϱ L w) (M := L / 2) (phi_continuous hϱ hw hwL)
    (fun _ hu => phi_eq_zero hϱ hw hu)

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
  have hcs : HasCompactSupport f := hasCompactSupport_of_support_subset_abs hsupp
  have hts := tsupport_subset_of_support_subset_abs hsupp
  have hsupp1 : ∀ u, deriv f u ≠ 0 → |u| ≤ Λ := by
    intro u hu
    have : u ∈ tsupport f := support_deriv_subset (Function.mem_support.mpr hu)
    exact abs_le.mpr (hts this)
  have hint : Integrable (deriv f) :=
    (hf.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcs.deriv
  have := norm_paperFT_le hint hsupp1 z
  rw [paperFT_deriv hf hcs, norm_mul, norm_neg, norm_mul, Complex.norm_I, one_mul,
    mul_comm] at this
  exact this

/-- The ℂ-valued φ² used in Φ := (φ²)^ is C² with support in [−L/2, L/2]. -/
theorem phiSqC_contDiff (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ContDiff ℝ 2 (fun u => (((phi ϱ L w u) ^ 2 : ℝ) : ℂ)) := by
  have h : ContDiff ℝ 2 (fun u => (phi ϱ L w u) ^ 2) :=
    ((phi_contDiff hϱ hw hwL).of_le (by norm_num)).pow 2
  exact ofRealCLM.contDiff.comp h

theorem phiSqC_support (hϱ : TaperProfile ϱ) (hw : 0 < w) (u : ℝ)
    (hu : (((phi ϱ L w u) ^ 2 : ℝ) : ℂ) ≠ 0) : |u| ≤ L / 2 := by
  by_contra h
  apply hu
  rw [phi_eq_zero hϱ hw (le_of_lt (not_le.mp h))]
  simp

theorem deriv_phiSqC (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    deriv (fun u => (((phi ϱ L w u) ^ 2 : ℝ) : ℂ))
      = fun u => ((deriv (fun u => phi ϱ L w u ^ 2) u : ℝ) : ℂ) :=
  deriv_ofReal_comp (((phi_contDiff hϱ hw hwL).differentiable (by norm_num)).pow 2)

theorem deriv_deriv_phiSqC (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    deriv (deriv (fun u => (((phi ϱ L w u) ^ 2 : ℝ) : ℂ)))
      = fun u => ((deriv (deriv (fun u => phi ϱ L w u ^ 2)) u : ℝ) : ℂ) := by
  have h2 : ContDiff ℝ 2 (fun u => (phi ϱ L w u) ^ 2) :=
    ((phi_contDiff hϱ hw hwL).of_le (by norm_num)).pow 2
  rw [deriv_phiSqC hϱ hw hwL]
  exact deriv_ofReal_comp ((h2.deriv' (n := 1)).differentiable (by norm_num))

/-- ∫ φ² ≤ L. -/
theorem integral_phi_sq_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, (phi ϱ L w u) ^ 2 ≤ L := by
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun u => sq_nonneg _)
    (phi_integrable hϱ hw hwL) (Eventually.of_forall fun u => ?_)) (integral_phi_le hϱ hw hwL)
  have h0 := phi_nonneg hϱ (L := L) (w := w) u
  have h1 := phi_le_one hϱ (L := L) (w := w) u
  nlinarith

theorem abs_phiHatR_le_norm (r : ℝ) : |phiHatR ϱ L w r| ≤ ‖phiHat ϱ L w r‖ :=
  Complex.abs_re_le_norm _

theorem abs_PhiR_le_norm (r : ℝ) : |PhiR ϱ L w r| ≤ ‖Phi ϱ L w r‖ :=
  Complex.abs_re_le_norm _

theorem abs_phiHatR_le_L (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |phiHatR ϱ L w r| ≤ L := by
  refine (abs_phiHatR_le_norm r).trans ?_
  have h := norm_phiHat_le hϱ hw hwL (r : ℂ)
  simpa using h

theorem abs_phiHatR_mul_abs_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |phiHatR ϱ L w r| * |r| ≤ 2 := by
  have h := norm_paperFT_mul_le ((phiC_contDiff hϱ hw hwL).of_le (by norm_num))
    (phiC_support hϱ hw) (r : ℂ)
  rw [deriv_ofReal_comp ((phi_contDiff hϱ hw hwL).differentiable (by norm_num))] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul, integral_abs_deriv_phi hϱ hw hwL] at h
  calc |phiHatR ϱ L w r| * |r| ≤ ‖phiHat ϱ L w r‖ * |r| :=
        mul_le_mul_of_nonneg_right (abs_phiHatR_le_norm r) (abs_nonneg r)
    _ ≤ 2 := h

theorem abs_phiHatR_mul_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |phiHatR ϱ L w r| * r ^ 2 ≤ cRho ϱ / w := by
  have hw0 : 0 < w := by linarith
  have h := norm_phiHat_mul_sq_le hϱ hw0 hwL (r : ℂ)
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul, sq_abs] at h
  calc |phiHatR ϱ L w r| * r ^ 2 ≤ ‖phiHat ϱ L w r‖ * r ^ 2 :=
        mul_le_mul_of_nonneg_right (abs_phiHatR_le_norm r) (sq_nonneg r)
    _ ≤ C1 ϱ L w := h
    _ = 2 * l1Deriv2 ϱ / w := C1_eq hϱ hw0 hwL
    _ ≤ cRho ϱ / w := div_le_div_of_nonneg_right (two_mul_l1Deriv2_le_cRho hϱ) hw0.le

theorem abs_PhiR_le_L (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |PhiR ϱ L w r| ≤ L := by
  refine (abs_PhiR_le_norm r).trans ?_
  have hint : Integrable (fun u => (((phi ϱ L w u) ^ 2 : ℝ) : ℂ)) :=
    ((phiSqC_contDiff hϱ hw hwL).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_of_support_subset_abs (phiSqC_support hϱ hw)))
  have h := norm_paperFT_le hint (phiSqC_support hϱ hw) (r : ℂ)
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul] at h
  refine h.trans ?_
  calc ∫ u, |phi ϱ L w u ^ 2| = ∫ u, phi ϱ L w u ^ 2 := by
        congr 1 with u; exact abs_of_nonneg (sq_nonneg _)
    _ ≤ L := integral_phi_sq_le hϱ hw hwL

theorem abs_PhiR_mul_abs_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |PhiR ϱ L w r| * |r| ≤ 2 := by
  have h := norm_paperFT_mul_le ((phiSqC_contDiff hϱ hw hwL).of_le (by norm_num))
    (phiSqC_support hϱ hw) (r : ℂ)
  rw [deriv_phiSqC hϱ hw hwL] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul, integral_abs_deriv_phi_sq hϱ hw hwL] at h
  calc |PhiR ϱ L w r| * |r| ≤ ‖Phi ϱ L w r‖ * |r| :=
        mul_le_mul_of_nonneg_right (abs_PhiR_le_norm r) (abs_nonneg r)
    _ ≤ 2 := h

theorem abs_PhiR_mul_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |PhiR ϱ L w r| * r ^ 2 ≤ cRho ϱ / w := by
  have hw0 : 0 < w := by linarith
  have h := norm_paperFT_mul_sq_le (phiSqC_contDiff hϱ hw0 hwL) (phiSqC_support hϱ hw0) (r : ℂ)
  rw [deriv_deriv_phiSqC hϱ hw0 hwL] at h
  simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_im, abs_zero, zero_mul,
    Real.exp_zero, one_mul, sq_abs] at h
  calc |PhiR ϱ L w r| * r ^ 2 ≤ ‖Phi ϱ L w r‖ * r ^ 2 :=
        mul_le_mul_of_nonneg_right (abs_PhiR_le_norm r) (sq_nonneg r)
    _ ≤ ∫ u, |deriv (deriv fun u => phi ϱ L w u ^ 2) u| := h
    _ ≤ cRho ϱ / w := integral_abs_deriv2_phi_sq_le hϱ hw hwL

/-- [eq:psidef] abstractly: the three bounds `|F| ≤ L`, `|F|·|r| ≤ 2`, `|F|·r² ≤ c_ϱ/w` give `|F| ≤ ψ`. -/
theorem abs_le_psi_of_bounds (hw : 0 < w) {F : ℝ → ℝ} (h0 : ∀ r, |F r| ≤ L)
    (h1 : ∀ r, |F r| * |r| ≤ 2) (h2 : ∀ r, |F r| * r ^ 2 ≤ cRho ϱ / w) (r : ℝ) :
    |F r| ≤ psi ϱ L w r := by
  unfold psi
  split_ifs with hr
  · exact h0 r
  · have hra : 0 < |r| := abs_pos.mpr hr
    refine le_min (h0 r) (le_min ?_ ?_)
    · rw [le_div_iff₀ hra]; exact h1 r
    · rw [le_div_iff₀ (by positivity), show w * r ^ 2 = r ^ 2 * w by ring, ← mul_assoc,
        ← le_div_iff₀ hw]
      exact h2 r

theorem abs_phiHatR_le_psi (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |phiHatR ϱ L w r| ≤ psi ϱ L w r :=
  abs_le_psi_of_bounds (by linarith) (abs_phiHatR_le_L hϱ (by linarith) hwL)
    (abs_phiHatR_mul_abs_le hϱ (by linarith) hwL) (abs_phiHatR_mul_sq_le hϱ hw hwL) r

theorem abs_PhiR_le_psi (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    |PhiR ϱ L w r| ≤ psi ϱ L w r :=
  abs_le_psi_of_bounds (by linarith) (abs_PhiR_le_L hϱ (by linarith) hwL)
    (abs_PhiR_mul_abs_le hϱ (by linarith) hwL) (abs_PhiR_mul_sq_le hϱ hw hwL) r

theorem psi_nonneg (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    0 ≤ psi ϱ L w r := PsiC.psi_nonneg (four_le_cRho hϱ) hw hwL r

theorem psi_even (r : ℝ) : psi ϱ L w (-r) = psi ϱ L w r := PsiC.psi_even r

theorem psi_le_L (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    psi ϱ L w r ≤ L := PsiC.psi_le_L (four_le_cRho hϱ) hw hwL r

theorem psi_mul_abs_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    psi ϱ L w r * |r| ≤ 2 := PsiC.psi_mul_abs_le (four_le_cRho hϱ) hw hwL r

theorem psi_mul_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) (r : ℝ) :
    psi ϱ L w r * r ^ 2 ≤ cRho ϱ / w := PsiC.psi_mul_sq_le (four_le_cRho hϱ) hw hwL r

theorem psi_abs (r : ℝ) : psi ϱ L w |r| = psi ϱ L w r := PsiC.psi_abs r

theorem psi_measurable : Measurable (psi ϱ L w) := PsiC.psi_measurable

theorem psi_le_rpow_neg_two (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) {r : ℝ}
    (hr : 0 < r) : psi ϱ L w r ≤ cRho ϱ / w * r ^ (-2:ℝ) :=
  PsiC.psi_le_rpow_neg_two (four_le_cRho hϱ) hw hwL hr

theorem continuous_paperFT_ofReal {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (fun r : ℝ => paperFT f r) := by
  unfold paperFT
  refine continuous_of_dominated (bound := fun u => ‖f u‖) (fun r => ?_) (fun r => ?_)
    hf.norm ?_
  · exact hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · refine Eventually.of_forall fun u => ?_
    rw [norm_mul, norm_cexp_I_mul]; simp
  · exact Eventually.of_forall fun u => by fun_prop

theorem continuous_phiHatR_aux (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Continuous (phiHatR ϱ L w) :=
  Complex.continuous_re.comp (continuous_paperFT_ofReal (phi_integrable hϱ hw hwL).ofReal)

theorem continuous_PhiR_aux (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Continuous (PhiR ϱ L w) := by
  unfold PhiR Phi
  refine Complex.continuous_re.comp (continuous_paperFT_ofReal ?_)
  exact (phiSqC_contDiff hϱ hw hwL).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_of_support_subset_abs (phiSqC_support hϱ hw))

theorem integral_psi_Ioi_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r in Ioi (0:ℝ), psi ϱ L w r ≤ 4 + 2 * Real.log (cRho ϱ * L / (4 * w)) :=
  PsiC.integral_psi_Ioi_le (four_le_cRho hϱ) hw hwL

theorem integral_psi_sq_mul_abs_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, psi ϱ L w r ^ 2 * |r| ≤ 8 + 8 * Real.log (cRho ϱ * L / (4 * w)) :=
  PsiC.integral_psi_sq_mul_abs_le (four_le_cRho hϱ) hw hwL

theorem integral_psi_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, psi ϱ L w r ^ 2 ≤ 8 * L :=
  PsiC.integral_psi_sq_le (four_le_cRho hϱ) hw hwL

theorem psi_integrable (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (psi ϱ L w) := PsiC.psi_integrable (four_le_cRho hϱ) hw hwL

theorem psi_sq_integrable (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => psi ϱ L w r ^ 2) := PsiC.psi_sq_integrable (four_le_cRho hϱ) hw hwL

theorem psi_sq_mul_abs_integrable (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => psi ϱ L w r ^ 2 * |r|) := by
  have h1 : Integrable (fun r => 2 * psi ϱ L w r) := (psi_integrable hϱ hw hwL).const_mul 2
  refine h1.mono' ((psi_measurable.pow_const 2).mul continuous_abs.measurable).aestronglyMeasurable
    (Eventually.of_forall fun r => ?_)
  have hp := psi_nonneg hϱ hw (by linarith) r
  rw [Real.norm_of_nonneg (by positivity)]
  calc psi ϱ L w r ^ 2 * |r| = psi ϱ L w r * (psi ϱ L w r * |r|) := by ring
    _ ≤ psi ϱ L w r * 2 := mul_le_mul_of_nonneg_left (psi_mul_abs_le hϱ hw (by linarith) r) hp
    _ = 2 * psi ϱ L w r := by ring

/-- Consequence packaged for [prop:trace]/[prop:mumu]: ∫ φ̂(r)² |r| dr ≤ 8 + 8 log(c_ϱ L/4w). -/
theorem integral_phiHatR_sq_mul_abs_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, phiHatR ϱ L w r ^ 2 * |r| ≤ 8 + 8 * Real.log (cRho ϱ * L / (4 * w)) :=
  PsiC.integral_sq_mul_abs_le_of_le_psi (four_le_cRho hϱ) hw hwL
    (fun r => abs_phiHatR_le_psi hϱ hw (by linarith) r)

theorem integral_PhiR_sq_mul_abs_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ x, PhiR ϱ L w x ^ 2 * |x| ≤ 8 + 8 * Real.log (cRho ϱ * L / (4 * w)) :=
  PsiC.integral_sq_mul_abs_le_of_le_psi (four_le_cRho hϱ) hw hwL
    (fun r => abs_PhiR_le_psi hϱ hw (by linarith) r)

/-- Used for [prop:trace] (μ/Π tails): `φ̂(r)² r²` is integrable … -/
theorem integrable_phiHatR_sq_mul_sq (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun r => phiHatR ϱ L w r ^ 2 * r ^ 2) := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  exact PsiC.integrable_sq_mul_sq_of_bounds (continuous_phiHatR_aux hϱ hw0 hwL')
    (div_nonneg (le_trans (by norm_num) (four_le_cRho hϱ)) hw0.le)
    (abs_phiHatR_mul_abs_le hϱ hw0 hwL') (abs_phiHatR_mul_sq_le hϱ hw hwL')

/-- … and `∫ φ̂(r)² r² dr ≤ 8 + 2 (c_ϱ/w)²` (from [eq:psidef]: `φ̂² r² ≤ 4` on `|r| ≤ 1`,
`≤ (c_ϱ/w)² r⁻²` on `|r| > 1`). -/
theorem integral_phiHatR_sq_mul_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ r, phiHatR ϱ L w r ^ 2 * r ^ 2 ≤ 8 + 2 * (cRho ϱ / w) ^ 2 := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  exact PsiC.integral_sq_mul_sq_le_of_bounds
    (div_nonneg (le_trans (by norm_num) (four_le_cRho hϱ)) hw0.le)
    (abs_phiHatR_mul_abs_le hϱ hw0 hwL') (abs_phiHatR_mul_sq_le hϱ hw hwL')

/-- Φ analogue (used for [prop:mumu]): `Φ(x)² x²` integrable … -/
theorem integrable_PhiR_sq_mul_sq (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    Integrable (fun x => PhiR ϱ L w x ^ 2 * x ^ 2) := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  exact PsiC.integrable_sq_mul_sq_of_bounds (continuous_PhiR_aux hϱ hw0 hwL')
    (div_nonneg (le_trans (by norm_num) (four_le_cRho hϱ)) hw0.le)
    (abs_PhiR_mul_abs_le hϱ hw0 hwL') (abs_PhiR_mul_sq_le hϱ hw hwL')

/-- … and `∫ Φ(x)² x² dx ≤ 8 + 2 (c_ϱ/w)²` (same ψ route as for φ̂). -/
theorem integral_PhiR_sq_mul_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 8 * w ≤ L) :
    ∫ x, PhiR ϱ L w x ^ 2 * x ^ 2 ≤ 8 + 2 * (cRho ϱ / w) ^ 2 := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  exact PsiC.integral_sq_mul_sq_le_of_bounds
    (div_nonneg (le_trans (by norm_num) (four_le_cRho hϱ)) hw0.le)
    (abs_PhiR_mul_abs_le hϱ hw0 hwL') (abs_PhiR_mul_sq_le hϱ hw hwL')

end Psi


end Taper

end Zeta23
