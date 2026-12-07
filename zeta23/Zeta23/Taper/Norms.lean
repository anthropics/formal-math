/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib
import Zeta23.Taper.Basic

open Complex MeasureTheory Real Set Filter Topology
open scoped FourierTransform

namespace Zeta23

namespace Taper

/-! ### [eq:phinorms] -/

section Norms
variable {ϱ : ℝ → ℝ} {L w : ℝ}

/-- A monotone function has nonnegative derivative wherever it is differentiable. -/
private lemma deriv_nonneg_of_monotone {f : ℝ → ℝ} (hf : Monotone f) {y : ℝ}
    (hd : DifferentiableAt ℝ f y) : 0 ≤ deriv f y := by
  refine ge_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field]
  rcases lt_or_gt_of_ne (hx : x ≠ y) with hlt | hgt
  · exact div_nonneg_of_nonpos (by linarith [hf hlt.le]) (by linarith)
  · exact div_nonneg (by linarith [hf hgt.le]) (by linarith)

private lemma rho_differentiable (hϱ : TaperProfile ϱ) : Differentiable ℝ ϱ :=
  hϱ.contDiff.differentiable (by norm_num)

private lemma deriv_eq_zero_of_eqOn_open {g : ℝ → ℝ} {S : Set ℝ} {c : ℝ} (hS : IsOpen S)
    (hg : ∀ v ∈ S, g v = c) {x : ℝ} (hx : x ∈ S) : deriv g x = 0 := by
  rw [(Filter.eventuallyEq_iff_exists_mem.mpr ⟨S, hS.mem_nhds hx, hg⟩).deriv_eq, deriv_const]

/-- Even-integrand reduction: `∫ℝ |G| = 2∫₀^{L/2} |G|` for `|G|` even, `G = 0` off `[−L/2, L/2]`. -/
private lemma integral_abs_eq_two_mul {G : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hcont : Continuous G)
    (habs_even : ∀ u, |G (-u)| = |G u|) (hzero : ∀ u : ℝ, L / 2 < |u| → G u = 0) :
    ∫ u, |G u| = 2 * ∫ u in (0 : ℝ)..(L / 2), |G u| := by
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun u => |G u|) volume a b :=
    fun a b => hcont.abs.intervalIntegrable a b
  have hleft : ∫ u in (-(L / 2))..(0 : ℝ), |G u| = ∫ u in (0 : ℝ)..(L / 2), |G u| := by
    simpa using (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := L / 2)
      (fun u => |G u|)).symm.trans (intervalIntegral.integral_congr fun x _ => habs_even x)
  rw [(MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (s := Icc (-(L / 2)) (L / 2)) fun u hu => by
      rw [hzero u (not_le.mp fun h => hu (abs_le.mp h)), abs_zero]).symm,
    MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _), hleft]
  ring

/-- For u > 0, φ′(u) = −ϱ′((L/2 − u)/w)/w. -/
private lemma deriv_phi_pos (hϱ : TaperProfile ϱ) (_hw : 0 < w) {u : ℝ} (hu : 0 < u) :
    deriv (phi ϱ L w) u = -(deriv ϱ ((L / 2 - u) / w) / w) := by
  have hev : phi ϱ L w =ᶠ[nhds u] (fun v => ϱ ((L / 2 - v) / w)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv using by unfold phi; rw [abs_of_pos hv]
  have hcomp : HasDerivAt (fun v : ℝ => ϱ ((L / 2 - v) / w))
      (deriv ϱ ((L / 2 - u) / w) * (-1 / w)) u :=
    ((rho_differentiable hϱ _).hasDerivAt).comp u (((hasDerivAt_id u).const_sub (L / 2)).div_const w)
  rw [hev.deriv_eq, hcomp.deriv]; ring

private lemma deriv_phi_nonpos (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : 0 < u) :
    deriv (phi ϱ L w) u ≤ 0 := by
  rw [deriv_phi_pos hϱ hw hu, neg_nonpos]
  exact div_nonneg (deriv_nonneg_of_monotone hϱ.monotone (rho_differentiable hϱ _)) hw.le

/-- `∫ℝ |F′| = 2 · F(0)` for an even `C¹` bump with `F = 0` off `[−M, M]` and `F′ ≤ 0` on `(0,∞)`
(used both for `Taper.phi`/`phi²` here and for `integral_abs_deriv_le_two` in `ModWindow.lean`). -/
theorem integral_abs_deriv_eq_two_mul {F : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (hF : ContDiff ℝ 1 F) (heven : ∀ u, F (-u) = F u)
    (hnonpos : ∀ u : ℝ, 0 < u → deriv F u ≤ 0)
    (hsupp : ∀ u : ℝ, M ≤ |u| → F u = 0) :
    ∫ u, |deriv F u| = 2 * F 0 := by
  have hdcont : Continuous (deriv F) := hF.continuous_deriv le_rfl
  have habs_even : ∀ u : ℝ, |deriv F (-u)| = |deriv F u| := fun u => by
    have h1 := deriv_comp_neg F u
    rw [show (fun x : ℝ => F (-x)) = F from funext heven] at h1
    rw [show deriv F (-u) = -deriv F u by linarith, abs_neg]
  have hzero_out : ∀ u : ℝ, (2 * M) / 2 < |u| → deriv F u = 0 := fun u hu =>
    deriv_eq_zero_of_eqOn_open (isOpen_lt continuous_const continuous_abs)
      (fun v hv => hsupp v hv.le) (by linarith : M < |u|)
  rw [integral_abs_eq_two_mul (L := 2 * M) (by linarith) hdcont habs_even hzero_out,
    show (2 * M) / 2 = M by ring]
  have habs : ∫ u in (0 : ℝ)..M, |deriv F u| = ∫ u in (0 : ℝ)..M, -(deriv F u) := by
    rw [intervalIntegral.integral_of_le hM.le, intervalIntegral.integral_of_le hM.le]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => abs_of_nonpos (hnonpos u hu.1)
  rw [habs, intervalIntegral.integral_neg, intervalIntegral.integral_deriv_eq_sub
    (fun x _ => (hF.differentiable (by norm_num)).differentiableAt) (hdcont.intervalIntegrable _ _),
    hsupp M (by rw [abs_of_pos hM])]
  ring

/-- [eq:phinorms]: "`‖φ'‖₁ = 2`". -/
theorem integral_abs_deriv_phi (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (phi ϱ L w) u| = 2 := by
  rw [integral_abs_deriv_eq_two_mul (M := L / 2) (by linarith)
    ((phi_contDiff hϱ hw hwL).of_le (by norm_num)) phi_even
    (fun _ hu => deriv_phi_nonpos hϱ hw hu) (fun _ hu => phi_eq_zero hϱ hw hu),
    phi_eq_one hϱ hw (by rw [abs_zero]; linarith), mul_one]

/-- [eq:phinorms]: "`‖(φ²)'‖₁ = 2`". -/
theorem integral_abs_deriv_phi_sq (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (fun u => phi ϱ L w u ^ 2) u| = 2 := by
  have hφ1 : ContDiff ℝ 1 (phi ϱ L w) := (phi_contDiff hϱ hw hwL).of_le (by norm_num)
  rw [integral_abs_deriv_eq_two_mul (M := L / 2) (by linarith) (hφ1.pow 2)
    (fun _ => by rw [phi_even]) (fun u hu => by
      have hpow : HasDerivAt (fun v => phi ϱ L w v ^ 2)
          ((2 : ℕ) * phi ϱ L w u ^ (2 - 1) * deriv (phi ϱ L w) u) u :=
        (((hφ1.differentiable (by norm_num)) u).hasDerivAt).pow 2
      rw [hpow.deriv]; norm_num
      exact mul_nonpos_of_nonneg_of_nonpos (by linarith [phi_nonneg hϱ (L := L) (w := w) u])
        (deriv_phi_nonpos hϱ hw hu))
    (fun _ hu => by rw [phi_eq_zero hϱ hw hu]; ring),
    phi_eq_one hϱ hw (by rw [abs_zero]; linarith)]
  ring

private lemma derivRho_zero_left (hϱ : TaperProfile ϱ) {x : ℝ} (hx : x < 0) : deriv ϱ x = 0 :=
  deriv_eq_zero_of_eqOn_open isOpen_Iio (fun v hv => hϱ.eq_zero v hv.le) hx

private lemma derivRho_zero_right (hϱ : TaperProfile ϱ) {x : ℝ} (hx : 1 < x) : deriv ϱ x = 0 :=
  deriv_eq_zero_of_eqOn_open isOpen_Ioi (fun v hv => hϱ.eq_one v hv.le) hx

private lemma derivRho_continuous (hϱ : TaperProfile ϱ) : Continuous (deriv ϱ) := hϱ.contDiff.continuous_deriv (by norm_num)

private lemma bddAbove_abs_derivRho (hϱ : TaperProfile ϱ) :
    BddAbove (Set.range fun x => |deriv ϱ x|) :=
  (derivRho_continuous hϱ).abs.bddAbove_range_of_hasCompactSupport
    ((HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      fun x hx => by
        by_contra h; rw [mem_Icc, not_and_or, not_le, not_le] at h
        exact hx (h.elim (derivRho_zero_left hϱ) (derivRho_zero_right hϱ))).comp_left abs_zero)

private lemma abs_derivRho_le (hϱ : TaperProfile ϱ) (y : ℝ) : |deriv ϱ y| ≤ supDeriv ϱ := le_ciSup (bddAbove_abs_derivRho hϱ) y

private lemma supDeriv_nonneg (hϱ : TaperProfile ϱ) : 0 ≤ supDeriv ϱ := le_trans (abs_nonneg _) (abs_derivRho_le hϱ 0)

private lemma l1Deriv2_nonneg (ϱ : ℝ → ℝ) : 0 ≤ l1Deriv2 ϱ := MeasureTheory.integral_nonneg fun _ => abs_nonneg _

private lemma deriv_phi_odd (_hϱ : TaperProfile ϱ) (v : ℝ) :
    deriv (phi ϱ L w) (-v) = -(deriv (phi ϱ L w) v) := by
  have h1 := deriv_comp_neg (phi ϱ L w) v
  rw [show (fun x : ℝ => phi ϱ L w (-x)) = phi ϱ L w from funext phi_even] at h1; linarith

/-- [eq:phinorms]: "`‖φ'‖_∞ = ‖ϱ'‖_∞ / w`" (we record `≤`, which is what is used). -/
theorem abs_deriv_phi_le (hϱ : TaperProfile ϱ) (hw : 0 < w) (_hwL : 2 * w ≤ L) (u : ℝ) :
    |deriv (phi ϱ L w) u| ≤ supDeriv ϱ / w := by
  have key : ∀ v : ℝ, 0 < v → |deriv (phi ϱ L w) v| ≤ supDeriv ϱ / w := fun v hv => by
    rw [deriv_phi_pos hϱ hw hv, abs_neg, abs_div, abs_of_pos hw]
    exact div_le_div_of_nonneg_right (abs_derivRho_le hϱ _) hw.le
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · rw [← neg_neg u, deriv_phi_odd hϱ, abs_neg]; exact key (-u) (by linarith)
  · have h0 := deriv_phi_odd hϱ (L := L) (w := w) 0
    rw [neg_zero] at h0; rw [show deriv (phi ϱ L w) 0 = 0 by linarith, abs_zero]
    exact div_nonneg (supDeriv_nonneg hϱ) hw.le
  · exact key u hu

/-- For u > 0, φ″(u) = ϱ″((L/2 − u)/w)/w². -/
private lemma deriv2_phi_pos (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : 0 < u) :
    deriv (deriv (phi ϱ L w)) u = deriv (deriv ϱ) ((L / 2 - u) / w) / w ^ 2 := by
  have hev : deriv (phi ϱ L w) =ᶠ[nhds u] (fun v => -(deriv ϱ ((L / 2 - v) / w) / w)) := by
    filter_upwards [isOpen_Ioi.mem_nhds hu] with v hv using deriv_phi_pos hϱ hw hv
  have hd2 := ((hϱ.contDiff.deriv' (n := 2)).differentiable (by norm_num) ((L / 2 - u) / w)).hasDerivAt
  have h' : HasDerivAt (fun v => -(deriv ϱ ((L / 2 - v) / w) / w))
      (-(deriv (deriv ϱ) ((L / 2 - u) / w) * (-1 / w) / w)) u := by
    simpa [Function.comp] using
      ((hd2.comp u (((hasDerivAt_id u).const_sub (L / 2)).div_const w)).div_const w).fun_neg
  rw [hev.deriv_eq, h'.deriv]; field_simp [hw.ne']

private lemma deriv_phi_contDiff (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ContDiff ℝ 2 (deriv (phi ϱ L w)) := (phi_contDiff hϱ hw hwL).deriv' (n := 2)

private lemma deriv2_phi_even (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) (v : ℝ) :
    deriv (deriv (phi ϱ L w)) (-v) = deriv (deriv (phi ϱ L w)) v := by
  have h1 := deriv_comp_neg (deriv (phi ϱ L w)) v
  rw [show (fun x : ℝ => deriv (phi ϱ L w) (-x)) = fun x => -(deriv (phi ϱ L w) x) from
    funext (deriv_phi_odd hϱ),
    ((((deriv_phi_contDiff hϱ hw hwL).differentiable (by norm_num)) v).hasDerivAt.fun_neg).deriv] at h1
  linarith

private lemma deriv2_phi_zero_out (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ}
    (hu : L / 2 < |u|) : deriv (deriv (phi ϱ L w)) u = 0 :=
  deriv_eq_zero_of_eqOn_open (isOpen_lt continuous_const continuous_abs)
    (fun _ hv => deriv_eq_zero_of_eqOn_open (isOpen_lt continuous_const continuous_abs)
      (fun _ hx => phi_eq_zero hϱ hw hx.le) hv) hu

/-- [eq:phinorms]: "`‖φ''‖₁ = 2‖ϱ''‖₁ / w`". -/
theorem integral_abs_deriv2_phi (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (deriv (phi ϱ L w)) u| = 2 * l1Deriv2 ϱ / w := by
  rw [integral_abs_eq_two_mul (by linarith)
    ((deriv_phi_contDiff hϱ hw hwL).continuous_deriv (by norm_num))
    (fun u => by rw [deriv2_phi_even hϱ hw hwL]) (fun _ hu => deriv2_phi_zero_out hϱ hw hu)]
  have hcongr : ∫ u in (0 : ℝ)..(L / 2), |deriv (deriv (phi ϱ L w)) u|
      = ∫ u in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) ((L / 2 - u) / w)| / w ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun u hu => by
      rw [deriv2_phi_pos hϱ hw hu.1, abs_div, abs_of_pos (by positivity : (0 : ℝ) < w ^ 2)]
  have hsub1 : ∫ u in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) ((L / 2 - u) / w)|
      = ∫ y in (0 : ℝ)..(L / 2), |deriv (deriv ϱ) (y / w)| := by
    simpa using intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := L / 2)
      (fun y => |deriv (deriv ϱ) (y / w)|) (L / 2)
  have hfull : ∫ y in (0 : ℝ)..(L / (2 * w)), |deriv (deriv ϱ) y| = l1Deriv2 ϱ := by
    have hone : (1 : ℝ) ≤ L / (2 * w) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    rw [l1Deriv2, intervalIntegral.integral_of_le (by linarith), ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [deriv_eq_zero_of_eqOn_open isOpen_Iio (fun _ hv => derivRho_zero_left hϱ hv) h, abs_zero]
    · rw [deriv_eq_zero_of_eqOn_open isOpen_Ioi (fun _ hv => derivRho_zero_right hϱ hv) (by linarith : 1 < x), abs_zero]
  rw [hcongr, intervalIntegral.integral_div, hsub1,
    intervalIntegral.integral_comp_div (a := (0 : ℝ)) (b := L / 2)
      (f := fun y => |deriv (deriv ϱ) y|) hw.ne', smul_eq_mul, zero_div, div_div, hfull]
  field_simp

/-- [eq:phinorms]: "`‖(φ²)''‖₁ ≤ c_ϱ / w`" (uses `w ≥ 1`). -/
theorem integral_abs_deriv2_phi_sq_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) :
    ∫ u, |deriv (deriv (fun u => phi ϱ L w u ^ 2)) u| ≤ cRho ϱ / w := by
  have hw0 : (0 : ℝ) < w := by linarith
  have hφ := phi_contDiff hϱ hw0 hwL
  have hφd : Differentiable ℝ (phi ϱ L w) := hφ.differentiable (by norm_num)
  have hφ'c : ContDiff ℝ 2 (deriv (phi ϱ L w)) := deriv_phi_contDiff hϱ hw0 hwL
  have hφcs := phi_hasCompactSupport hϱ (L := L) hw0
  have hsq1 : deriv (fun v => phi ϱ L w v ^ 2) = fun v => 2 * phi ϱ L w v * deriv (phi ϱ L w) v :=
    funext fun v => by
      have hpow : HasDerivAt (fun x => phi ϱ L w x ^ 2)
          ((2 : ℕ) * phi ϱ L w v ^ (2 - 1) * deriv (phi ϱ L w) v) v := (hφd v).hasDerivAt.pow 2
      rw [hpow.deriv]; norm_num
  have hid : ∀ u : ℝ, deriv (deriv (fun v => phi ϱ L w v ^ 2)) u
      = 2 * deriv (phi ϱ L w) u * deriv (phi ϱ L w) u
        + 2 * phi ϱ L w u * deriv (deriv (phi ϱ L w)) u := fun u => by
    rw [hsq1]
    have h3 : HasDerivAt (fun v => 2 * phi ϱ L w v * deriv (phi ϱ L w) v)
        (2 * deriv (phi ϱ L w) u * deriv (phi ϱ L w) u
          + 2 * phi ϱ L w u * deriv (deriv (phi ϱ L w)) u) u :=
      ((hφd u).hasDerivAt.const_mul 2).mul ((hφ'c.differentiable (by norm_num) u).hasDerivAt)
    exact h3.deriv
  have hint1 : Integrable (fun u => |deriv (phi ϱ L w) u|) :=
    hφ'c.continuous.abs.integrable_of_hasCompactSupport (hφcs.deriv.comp_left (g := fun t => |t|) abs_zero)
  have hint2 : Integrable (fun u => |deriv (deriv (phi ϱ L w)) u|) :=
    (hφ'c.continuous_deriv (by norm_num)).abs.integrable_of_hasCompactSupport
      (hφcs.deriv.deriv.comp_left (g := fun t => |t|) abs_zero)
  have hint_lhs : Integrable (fun u => |deriv (deriv (fun v => phi ϱ L w v ^ 2)) u|) :=
    (((hφ.pow 2).deriv' (n := 2)).continuous_deriv (by norm_num)).abs.integrable_of_hasCompactSupport
      (((hφcs.comp_left (g := fun t => t ^ 2) (by norm_num)).deriv.deriv).comp_left (g := fun t => |t|) abs_zero)
  calc ∫ u, |deriv (deriv (fun u => phi ϱ L w u ^ 2)) u|
      ≤ ∫ u, (2 * (supDeriv ϱ / w) * |deriv (phi ϱ L w) u| + 2 * |deriv (deriv (phi ϱ L w)) u|) := by
        refine MeasureTheory.integral_mono hint_lhs ((hint1.const_mul _).add (hint2.const_mul 2)) fun u => ?_
        rw [hid u]
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_two]
          nlinarith [mul_le_mul_of_nonneg_right (abs_deriv_phi_le hϱ hw0 hwL u) (abs_nonneg (deriv (phi ϱ L w) u))]
        · rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (phi_nonneg hϱ u)]
          nlinarith [phi_le_one hϱ (L := L) (w := w) u, abs_nonneg (deriv (deriv (phi ϱ L w)) u)]
    _ = 2 * (supDeriv ϱ / w) * (∫ u, |deriv (phi ϱ L w) u|)
        + 2 * ∫ u, |deriv (deriv (phi ϱ L w)) u| := by
        rw [MeasureTheory.integral_add (hint1.const_mul _) (hint2.const_mul 2),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
    _ = cRho ϱ / w := by
        rw [integral_abs_deriv_phi hϱ hw0 hwL, integral_abs_deriv2_phi hϱ hw0 hwL, cRho_eq]
        field_simp; ring

/-- [eq:phinorms]: "`c_ϱ (≥ 4)`". -/
theorem four_le_cRho (hϱ : TaperProfile ϱ) : 4 ≤ cRho ϱ := by
  have hle : ∫ y in (0 : ℝ)..1, deriv ϱ y ≤ ∫ y in (0 : ℝ)..1, supDeriv ϱ :=
    intervalIntegral.integral_mono_on (by norm_num)
      ((derivRho_continuous hϱ).intervalIntegrable _ _) intervalIntegrable_const
      fun x _ => (le_abs_self _).trans (abs_derivRho_le hϱ x)
  rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => rho_differentiable hϱ x)
    ((derivRho_continuous hϱ).intervalIntegrable _ _), hϱ.eq_one 1 le_rfl,
    hϱ.eq_zero 0 le_rfl, sub_zero, intervalIntegral.integral_const, sub_zero, one_smul] at hle
  rw [cRho_eq]; linarith [l1Deriv2_nonneg ϱ]

theorem two_mul_l1Deriv2_le_cRho (hϱ : TaperProfile ϱ) : 2 * l1Deriv2 ϱ ≤ cRho ϱ := by
  rw [cRho_eq]; linarith [l1Deriv2_nonneg ϱ, supDeriv_nonneg hϱ]

theorem C1_eq (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L) :
    C1 ϱ L w = 2 * l1Deriv2 ϱ / w := integral_abs_deriv2_phi hϱ hw hwL

/-- "Finally `C₁ ≤ 2‖ϱ''‖₁` as `w ≥ 1`" [prop:tail proof, last lines]. -/
theorem C1_le (hϱ : TaperProfile ϱ) (hw : 1 ≤ w) (hwL : 2 * w ≤ L) :
    C1 ϱ L w ≤ 2 * l1Deriv2 ϱ := by
  rw [C1_eq hϱ (by linarith) hwL]
  exact div_le_self (by linarith [l1Deriv2_nonneg ϱ]) hw

end Norms

/-! ### [eq:abdef]: "`1 − 2w/L ≤ b ≤ a ≤ 1`" -/

section AB
variable {ϱ : ℝ → ℝ} {L w : ℝ}

private lemma integral_one_Icc_symm {a : ℝ} (ha : 0 ≤ a) :
    ∫ _ in Icc (-a) a, (1 : ℝ) = 2 * a := by
  rw [MeasureTheory.setIntegral_const, MeasureTheory.measureReal_def, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_one]; ring

variable (hϱ : TaperProfile ϱ) (hw : 0 < w) (hwL : 2 * w ≤ L)
include hϱ hw hwL

private lemma integrable_phi_pow {n : ℕ} (hn : 0 < n) : Integrable (fun u => phi ϱ L w u ^ n) :=
  ((phi_continuous hϱ hw hwL).pow n).integrable_of_hasCompactSupport
    ((phi_hasCompactSupport hϱ hw).comp_left (g := (· ^ n)) (by simp [zero_pow hn.ne']))

theorem bConst_le_aConst : bConst ϱ L w ≤ aConst ϱ L w := by
  refine mul_le_mul_of_nonneg_left (MeasureTheory.integral_mono
    (integrable_phi_pow hϱ hw hwL (by norm_num)) (integrable_phi_pow hϱ hw hwL two_pos)
    fun u => ?_) (inv_nonneg.mpr (by linarith))
  have hp2 : phi ϱ L w u ^ 2 ≤ 1 := pow_le_one₀ (phi_nonneg hϱ u) (phi_le_one hϱ u)
  nlinarith [mul_le_mul_of_nonneg_left hp2 (sq_nonneg (phi ϱ L w u))]

theorem aConst_le_one : aConst ϱ L w ≤ 1 := by
  have hL : 0 < L := by linarith
  have hle : ∫ u : ℝ, phi ϱ L w u ^ 2 ≤ L := by
    rw [(MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      rw [phi_eq_zero hϱ hw (not_le.mp fun h => hu (abs_le.mp h)).le]; ring).symm]
    exact (MeasureTheory.setIntegral_mono_on (g := fun _ => (1 : ℝ))
      (integrable_phi_pow hϱ hw hwL two_pos).integrableOn
      (MeasureTheory.integrableOn_const (by simp)) measurableSet_Icc fun u _ => by
        nlinarith [phi_nonneg hϱ (L := L) (w := w) u, phi_le_one hϱ (L := L) (w := w) u]).trans_eq
      (by rw [integral_one_Icc_symm (by linarith)]; ring)
  exact (mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq (inv_mul_cancel₀ hL.ne')

theorem one_sub_le_bConst : 1 - 2 * w / L ≤ bConst ϱ L w := by
  have hL : 0 < L := by linarith
  have hkey : L - 2 * w ≤ ∫ u : ℝ, phi ϱ L w u ^ 4 :=
    ((by rw [integral_one_Icc_symm (by linarith)]; ring :
      L - 2 * w = ∫ _ in Icc (-(L / 2 - w)) (L / 2 - w), (1 : ℝ)).trans
      (MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun u hu => by
        rw [phi_eq_one hϱ hw (abs_le.mpr hu)]; ring)).trans_le
      (MeasureTheory.setIntegral_le_integral (integrable_phi_pow hϱ hw hwL (by norm_num))
        (Eventually.of_forall fun _ => by positivity))
  exact (by field_simp : 1 - 2 * w / L = L⁻¹ * (L - 2 * w)).trans_le
    (mul_le_mul_of_nonneg_left hkey (by positivity))

end AB

end Taper

end Zeta23
