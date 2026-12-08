/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmD/Window.lean — [thm:D], the concrete Montgomery–Taylor window:
  φ_D(u) := √(cos(√2 λ u/L)) · φ_flat(u) = phiM (cosD lam L) ϱ L w u.

The admissibility and moment/autocorrelation machinery live generically in `Zeta23/ThmD/ModWindow.lean`;
this file supplies the `ModFactor` instance `modFactor_cosD`, the moment bounds `aD_close`, `bD_close`,
the closed-form sharp autocorrelation `Cfun` and its y-moment giving `jD_close`, and `gD_deriv_facts`.
-/
import Zeta23.ThmD.ModWindow
import Zeta23.ThmD.Functional

noncomputable section

open Real Set MeasureTheory

namespace Zeta23
namespace ThmD

/-- the Montgomery–Taylor modulating factor `√(v*_λ(u/L))`. -/
def cosD (lam L : ℝ) (u : ℝ) : ℝ := Real.sqrt (vStar lam (u / L))

/-- the Montgomery–Taylor window: `φ_D(u) := √(v*_λ(u/L)) · (ramp taper)`. -/
def phiD (ϱ : ℝ → ℝ) (lam L w : ℝ) (u : ℝ) : ℝ := phiM (cosD lam L) ϱ L w u

/-- explicit window constant for `φ_D`. -/
def cDT (ϱ : ℝ → ℝ) (_lam : ℝ) : ℝ := cMod ϱ 2 16

variable {ϱ : ℝ → ℝ} {lam L w : ℝ}

/-! ### pointwise facts and the `ModFactor` instance -/

theorem phiD_even (u : ℝ) : phiD ϱ lam L w (-u) = phiD ϱ lam L w u := by
  simp only [phiD, phiM, cosD, vStar, Taper.phi_even, neg_div, mul_neg, Real.cos_neg]

theorem phiD_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : L / 2 ≤ |u|) :
    phiD ϱ lam L w u = 0 :=
  phiM_eq_zero hϱ hw hu

/-- on `|u| < 2L/3` (`0 < λ ≤ 1`, `L > 0`), `vStar lam (u / L) > 1/2`. -/
private lemma vStar_gt_half (h0 : 0 < lam) (h1 : lam ≤ 1) (hL : 0 < L) {u : ℝ}
    (hu : |u| < 2 * L / 3) : 1 / 2 < vStar lam (u / L) := by
  have hs32 : Real.sqrt 2 ≤ 3 / 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have habs : |Real.sqrt 2 * lam * (u / L)| < 1 := by
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * lam), abs_of_pos hL]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul hs32 h1 h0.le (by norm_num)) (by positivity)).trans_lt
      (by linarith [(div_lt_iff₀ hL).mpr (by linarith : |u| < 2 / 3 * L)])
  have harg2 : (Real.sqrt 2 * lam * (u / L)) ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (Real.sqrt 2 * lam * (u / L))]
  unfold vStar; linarith [Real.one_sub_sq_div_two_le_cos (x := Real.sqrt 2 * lam * (u / L))]

private lemma vStar_pos_core (h0 : 0 < lam) (h1 : lam ≤ 1) {s : ℝ}
    (hs : s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) : 0 < vStar lam s := by
  have h := vStar_gt_half h0 h1 one_pos (u := s) (by linarith [abs_le.mpr ⟨hs.1, hs.2⟩])
  simpa using (by linarith : (0 : ℝ) < vStar lam (s / 1))

private lemma hasDerivAt_vStar_arg (u : ℝ) :
    HasDerivAt (fun u : ℝ => Real.sqrt 2 * lam * (u / L)) (Real.sqrt 2 * lam * (1 / L)) u := by
  simpa using ((hasDerivAt_id u).div_const L).const_mul (Real.sqrt 2 * lam)

private lemma hasDerivAt_vStar (u : ℝ) :
    HasDerivAt (fun u : ℝ => vStar lam (u / L))
      (-(Real.sqrt 2 * lam / L) * Real.sin (Real.sqrt 2 * lam * (u / L))) u :=
  ((Real.hasDerivAt_cos _).comp u (hasDerivAt_vStar_arg u)).congr_deriv (by ring)

private lemma hasDerivAt_vStar' (u : ℝ) :
    HasDerivAt (fun u : ℝ => -(Real.sqrt 2 * lam / L) * Real.sin (Real.sqrt 2 * lam * (u / L)))
      (-(Real.sqrt 2 * lam / L) ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) u :=
  (((Real.hasDerivAt_sin _).comp u (hasDerivAt_vStar_arg u)).const_mul _).congr_deriv (by ring)

/-- `cosD lam L` satisfies `ModFactor` with `A = 2`, `B = 16`. -/
theorem modFactor_cosD (h0 : 0 < lam) (h1 : lam ≤ 1) (hL : 0 < L) :
    ModFactor (cosD lam L) L 2 16 := by
  set ω : ℝ := Real.sqrt 2 * lam / L with hωdef
  have hs32 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hω0 : 0 ≤ ω := by positivity
  have hωle : ω ≤ 2 / L := by rw [hωdef]; gcongr; nlinarith
  set U : Set ℝ := Ioo (-(L / 2 + L / 6)) (L / 2 + L / 6) with hUdef
  have hUc : ∀ u ∈ U, 1 / 2 < vStar lam (u / L) := fun u hu =>
    vStar_gt_half h0 h1 hL (abs_lt.mpr ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hcoreU : ∀ u, |u| ≤ L / 2 → u ∈ U := fun u hu => ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
  have hsqrt_ge : ∀ u ∈ U, 1 / 2 ≤ cosD lam L u := fun u hu =>
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2) ▸ Real.sqrt_le_sqrt (by linarith [hUc u hu])
  have hsqrt_le : ∀ u, cosD lam L u ≤ 1 := fun u => Real.sqrt_one ▸ Real.sqrt_le_sqrt (Real.cos_le_one _)
  set q1 : ℝ → ℝ := fun u => (-(ω * Real.sin (Real.sqrt 2 * lam * (u / L)))) / (2 * cosD lam L u) with hq1def
  have hq1 : ∀ u ∈ U, HasDerivAt (cosD lam L) (q1 u) u := fun u hu =>
    ((hasDerivAt_vStar (lam := lam) (L := L) u).sqrt (by linarith [hUc u hu])).congr_deriv
      (by simp only [hq1def, hωdef, cosD]; ring)
  have hq1_le : ∀ u ∈ U, |q1 u| ≤ ω := fun u hu => by
    have hden : 1 ≤ |2 * cosD lam L u| := by rw [abs_of_pos (by linarith [hsqrt_ge u hu])]; linarith [hsqrt_ge u hu]
    rw [hq1def, abs_div, abs_neg, abs_mul, abs_of_nonneg hω0]
    exact (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hω0) one_pos hden).trans_eq (by ring)
  refine ⟨by norm_num, by norm_num,
    fun u => by simp only [cosD, vStar, neg_div, mul_neg, Real.cos_neg],
    fun _ => Real.sqrt_nonneg _, fun u _ => hsqrt_le u, ?_, ⟨L / 6, by positivity, ?_⟩,
    fun u hu => (hq1 u (hcoreU u hu)).deriv ▸ (hq1_le u (hcoreU u hu)).trans hωle, ?_⟩
  · intro x hx y hy hxy
    have hyd : y / L ≤ 1 / 2 := (div_le_iff₀ hL).mpr (by linarith [hy.2])
    exact Real.sqrt_le_sqrt (Real.cos_le_cos_of_nonneg_of_le_pi (mul_nonneg (by positivity) (div_nonneg hx.1 hL.le))
      (by nlinarith [mul_le_mul hs32 h1 h0.le (by norm_num), div_nonneg hy.1 hL.le, Real.pi_gt_three]) (by gcongr))
  · exact fun u hu => ((Real.contDiff_cos.comp (by fun_prop : ContDiff ℝ 2 fun x =>
      Real.sqrt 2 * lam * (x / L))).contDiffAt.sqrt (by
        have := hUc u hu; unfold vStar at this; dsimp only [Function.comp_apply]; linarith)).contDiffWithinAt
  · intro u hu
    have huU := hcoreU u hu
    have hEq : deriv (cosD lam L) =ᶠ[nhds u] q1 := by
      filter_upwards [isOpen_Ioo.mem_nhds huU] with v hv using (hq1 v hv).deriv
    have hnum : HasDerivAt (fun x => -(ω * Real.sin (Real.sqrt 2 * lam * (x / L))))
        (-(ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L)))) u := by
      simpa [hωdef, neg_mul] using hasDerivAt_vStar' (lam := lam) (L := L) u
    rw [hEq.deriv_eq, (show HasDerivAt q1 _ u from hnum.div ((hq1 u huU).const_mul 2) (by linarith [hsqrt_ge u huU])).deriv, abs_div]
    have hdenge : 1 ≤ |(2 * cosD lam L u) ^ 2| := by rw [abs_of_pos (by nlinarith [hsqrt_ge u huU])]; nlinarith [hsqrt_ge u huU]
    have h1' : |-(ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * (2 * cosD lam L u)| ≤ 2 * ω ^ 2 := by
      rw [abs_mul, abs_neg, abs_mul, abs_pow, abs_of_nonneg hω0,
        abs_of_pos (show 0 < 2 * cosD lam L u by linarith [hsqrt_ge u huU]), mul_assoc]
      have : |Real.cos (Real.sqrt 2 * lam * (u / L))| * (2 * cosD lam L u) ≤ 2 := by
        nlinarith [Real.abs_cos_le_one (Real.sqrt 2 * lam * (u / L)), hsqrt_le u, hsqrt_ge u huU,
          abs_nonneg (Real.cos (Real.sqrt 2 * lam * (u / L)))]
      nlinarith [sq_nonneg ω]
    have h2' : |-(ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * (2 * q1 u)| ≤ 2 * ω ^ 2 := by
      rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hω0, abs_two, mul_assoc]
      have : |Real.sin (Real.sqrt 2 * lam * (u / L))| * (2 * |q1 u|) ≤ 2 * ω := by
        nlinarith [Real.abs_sin_le_one (Real.sqrt 2 * lam * (u / L)), hq1_le u huU, abs_nonneg (q1 u)]
      nlinarith
    have hnum : |-(ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * (2 * cosD lam L u)
        - -(ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * (2 * q1 u)| ≤ 4 * ω ^ 2 :=
      (abs_sub _ _).trans (by linarith)
    exact (div_le_div₀ (by positivity) hnum one_pos hdenge).trans (by
      rw [div_one]; nlinarith [pow_le_pow_left₀ hω0 hωle 2, show 4 * (2 / L) ^ 2 = 16 / L ^ 2 by ring])

/-! ### moments a_D and b_D -/

private lemma cosD_sq_core (h0 : 0 < lam) (h1 : lam ≤ 1) (hL : 0 < L) {u : ℝ}
    (hu : u ∈ Icc (-(L / 2)) (L / 2)) : cosD lam L u ^ 2 = vStar lam (u / L) :=
  Real.sq_sqrt (by linarith [vStar_gt_half h0 h1 hL (u := u) (by linarith [abs_le.mpr ⟨hu.1, hu.2⟩])])

/-- a_D := L⁻¹∫φ_D²;  |a_D − a*_λ| ≤ 4w/L. -/
theorem aD_close (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) :
    |L⁻¹ * (∫ u, phiD ϱ lam L w u ^ 2) - aStar lam| ≤ 4 * w / L := by
  have h := mod_moment_close (f := cosD lam L) (v := vStar lam) (w := w) (k := 1) hϱ (by linarith)
    (by linarith) one_pos (fun u hu => cosD_sq_core h0 h1 (by linarith) hu)
    (by unfold vStar; fun_prop) (fun s _ => Real.abs_cos_le_one _)
  simp only [mul_one, pow_one] at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-- b_D := L⁻¹∫φ_D⁴;  |b_D − b*_λ| ≤ 4w/L. -/
theorem bD_close (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) :
    |L⁻¹ * (∫ u, phiD ϱ lam L w u ^ 4) - bStar lam| ≤ 4 * w / L :=
  (mod_moment_close (f := cosD lam L) (v := vStar lam) (w := w) (k := 2) hϱ (by linarith)
    (by linarith) two_pos (fun u hu => cosD_sq_core h0 h1 (by linarith) hu)
    (by unfold vStar; fun_prop) (fun s _ => Real.abs_cos_le_one _)).trans
      (div_le_div_of_nonneg_right (by linarith) (by linarith))

/-! ### jD_close: closed-form sharp autocorrelation and its y-moment -/

/-- the sharp-cutoff comparison autocorrelation, in closed form:
Cfun y := (L−y)/2 · cos(ω̃y) + sin(ω̃(L−y))/(2ω̃), ω̃ := √2λ/L. -/
def Cfun (lam L : ℝ) (y : ℝ) : ℝ :=
  (L - y) / 2 * Real.cos (Real.sqrt 2 * lam * (1 / L) * y)
    + Real.sin (Real.sqrt 2 * lam * (1 / L) * (L - y)) / (2 * (Real.sqrt 2 * lam * (1 / L)))

/-- product-to-sum evaluation: ∫ u in −L/2..(L/2−y), v(u/L)·v((u+y)/L) du = Cfun y. -/
theorem integral_cos_overlap (h0 : 0 < lam) (hL : 0 < L) (y : ℝ) :
    ∫ u in (-(L / 2))..(L / 2 - y), vStar lam (u / L) * vStar lam ((u + y) / L)
      = Cfun lam L y := by
  have hωpos : (0 : ℝ) < Real.sqrt 2 * lam * (1 / L) := by positivity
  set ω : ℝ := Real.sqrt 2 * lam * (1 / L) with hωdef
  have hH : ∀ u : ℝ, HasDerivAt (fun u => Real.cos (ω * y) * u / 2
      + Real.sin (ω * (2 * u + y)) / (4 * ω))
      (vStar lam (u / L) * vStar lam ((u + y) / L)) u := fun u => by
    refine (((((hasDerivAt_id u).const_mul (Real.cos (ω * y))).div_const 2).add
      (((Real.hasDerivAt_sin (ω * (2 * u + y))).comp u
        ((((hasDerivAt_id u).const_mul (2 : ℝ)).add_const y).const_mul ω)).div_const (4 * ω)))).congr_deriv ?_
    unfold vStar
    rw [show Real.sqrt 2 * lam * (u / L) = ω * u by rw [hωdef]; ring,
      show Real.sqrt 2 * lam * ((u + y) / L) = ω * (u + y) by rw [hωdef]; ring,
      show ω * y = ω * (u + y) - ω * u by ring,
      show ω * (2 * u + y) = ω * (u + y) + ω * u by ring, Real.cos_sub, Real.cos_add]
    field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hH u)
    (Continuous.intervalIntegrable (by unfold vStar; fun_prop) _ _),
    Cfun, ← hωdef, show ω * (2 * (L / 2 - y) + y) = ω * (L - y) by ring,
    show ω * (2 * -(L / 2) + y) = -(ω * (L - y)) by ring, Real.sin_neg]
  field_simp; ring

/-- the y-moment of the sharp autocorrelation, in closed form. -/
theorem integral_Cfun_moment (h0 : 0 < lam) (_h1 : lam ≤ 1) (hL : 0 < L) :
    ∫ y in (0 : ℝ)..L, Cfun lam L y * y
      = L ^ 3 / 2 * (Real.sin (2 * theta lam) / (8 * theta lam ^ 3)
        - Real.cos (2 * theta lam) / (4 * theta lam ^ 2)) := by
  have hωpos : (0 : ℝ) < Real.sqrt 2 * lam * (1 / L) := by positivity
  set ω : ℝ := Real.sqrt 2 * lam * (1 / L) with hωdef
  have hθ : 0 < theta lam := theta_pos h0
  have hωL : ω * L = 2 * theta lam := by
    rw [hωdef, theta]; field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  set H : ℝ → ℝ := fun y => (((L * y - y ^ 2) / ω + 2 / ω ^ 3) * Real.sin (ω * y)
      + ((L - 2 * y) / ω ^ 2) * Real.cos (ω * y)) / 2
    + ((y / ω) * Real.cos (ω * (L - y)) + Real.sin (ω * (L - y)) / ω ^ 2) / (2 * ω) with hHdef
  have hH : ∀ y : ℝ, HasDerivAt H (Cfun lam L y * y) y := fun y => by
    have hlin1 : HasDerivAt (fun y : ℝ => ω * y) ω y := by simpa using (hasDerivAt_id y).const_mul ω
    have hlin2 : HasDerivAt (fun y : ℝ => ω * (L - y)) (ω * (-1)) y :=
      ((hasDerivAt_id y).const_sub L).const_mul ω
    have hp1 : HasDerivAt (fun y : ℝ => (L * y - y ^ 2) / ω + 2 / ω ^ 3) ((L * 1 - 2 * y) / ω) y :=
      ((((hasDerivAt_id y).const_mul L).sub (by simpa using hasDerivAt_pow 2 y)).div_const ω).add_const _
    have hp2 : HasDerivAt (fun y : ℝ => (L - 2 * y) / ω ^ 2) (-(2 * 1) / ω ^ 2) y :=
      (by simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).const_sub L :
        HasDerivAt (fun y : ℝ => L - 2 * y) (-(2 * 1)) y).div_const (ω ^ 2)
    have hp3 : HasDerivAt (fun y : ℝ => y / ω) (1 / ω) y := by simpa using (hasDerivAt_id y).div_const ω
    refine ((((hp1.mul ((Real.hasDerivAt_sin _).comp y hlin1)).add
      (hp2.mul ((Real.hasDerivAt_cos _).comp y hlin1))).div_const 2).add
      (((hp3.mul ((Real.hasDerivAt_cos _).comp y hlin2)).add
        (((Real.hasDerivAt_sin _).comp y hlin2).div_const (ω ^ 2))).div_const (2 * ω))).congr_deriv ?_
    unfold Cfun; rw [← hωdef]; dsimp only [Function.comp_apply]; field_simp [hωpos.ne']; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hH y)
    (Continuous.intervalIntegrable (by unfold Cfun; rw [← hωdef]; fun_prop) _ _), hHdef]
  simp only [mul_zero, sub_self, sub_zero, hωL, Real.sin_zero, Real.cos_zero]
  rw [show ω = 2 * theta lam / L from (eq_div_iff hL.ne').mpr hωL]; field_simp; ring

/-- J_D := (2/L³)∫_0^L g_D(y)·y dy, g_D = φ_D² ⋆ φ_D² [eq:abJ];  |J_D − J*_λ| ≤ 16w/L. -/
theorem jD_close (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) :
    |2 / L ^ 3 * (∫ y in (0 : ℝ)..L, Params.autocorr (fun u => phiD ϱ lam L w u ^ 2) y * y)
      - jStar lam| ≤ 16 * w / L := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hf := modFactor_cosD h0 h1 hL
  set A : ℝ → ℝ := Params.autocorr (fun u => phiD ϱ lam L w u ^ 2)
  have hAcont : Continuous A := Taper.autocorr_continuous_of_support _ (M := L / 2)
    ((phiM_contDiff hf hϱ hw0 hwL').pow 2).continuous
    (fun u hu => by simp only [phiD, phiM_eq_zero hϱ hw0 hu, zero_pow two_ne_zero])
  have hsplit : ∫ y in (0 : ℝ)..L, A y * y
      = (∫ y in (0 : ℝ)..L, (A y - Cfun lam L y) * y) + ∫ y in (0 : ℝ)..L, Cfun lam L y * y := by
    rw [intervalIntegral.integral_congr fun y _ => show (A y - Cfun lam L y) * y = A y * y - Cfun lam L y * y by ring,
      intervalIntegral.integral_sub
        (show IntervalIntegrable (fun y : ℝ => A y * y) volume 0 L from (hAcont.mul continuous_id).intervalIntegrable 0 L)
        ((show Continuous (fun y : ℝ => Cfun lam L y * y) from by unfold Cfun; fun_prop).intervalIntegrable 0 L)]; ring
  have hcmp : |∫ y in (0 : ℝ)..L, (A y - Cfun lam L y) * y| ≤ 4 * w * L * L := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * w * L)
      (f := fun y => (A y - Cfun lam L y) * y) (a := 0) (b := L) fun y hy => by
        rw [Set.uIoc_of_le hL.le] at hy; rw [Real.norm_eq_abs, abs_mul, abs_of_pos hy.1]
        exact mul_le_mul (autocorr_phiMsq_close hf hϱ hw0 hwL' (fun u hu => cosD_sq_core h0 h1 hL hu)
          (by unfold vStar; fun_prop) (fun s hs => (vStar_pos_core h0 h1 hs).le) (fun s _ => Real.cos_le_one _)
          hy.1.le hy.2 (integral_cos_overlap h0 hL y)) hy.2 hy.1.le (by positivity)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL] at hb; exact hb.trans_eq (by ring)
  rw [show 2 / L ^ 3 * (∫ y in (0 : ℝ)..L, A y * y) - jStar lam
      = 2 / L ^ 3 * (∫ y in (0 : ℝ)..L, (A y - Cfun lam L y) * y) by
        rw [hsplit, mul_add, show 2 / L ^ 3 * ∫ y in (0 : ℝ)..L, Cfun lam L y * y = jStar lam by
          rw [integral_Cfun_moment h0 h1 hL, jStar_closed h0 h1]; field_simp]; ring,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / L ^ 3)]
  exact (mul_le_mul_of_nonneg_left hcmp (by positivity)).trans (by
    rw [show 2 / L ^ 3 * (4 * w * L * L) = 8 * w / L by field_simp; ring]; gcongr; linarith)

/-- the φ_D²-instance: g_D := autocorr(φ_D²) is C¹ with |g_D'| ≤ 2. -/
theorem gD_deriv_facts (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Differentiable ℝ (Params.autocorr (fun u => phiD ϱ lam L w u ^ 2))
      ∧ Continuous (deriv (Params.autocorr (fun u => phiD ϱ lam L w u ^ 2)))
      ∧ ∀ y : ℝ, |deriv (Params.autocorr (fun u => phiD ϱ lam L w u ^ 2)) y| ≤ 2 :=
  phiM_sq_deriv_facts (modFactor_cosD h0 h1 (by linarith)) hϱ hw hwL

end ThmD
end Zeta23
