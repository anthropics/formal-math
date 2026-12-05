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
def cosD (lam L : ℝ) (u : ℝ) : ℝ :=
  Real.sqrt (vStar lam (u / L))

/-- the Montgomery–Taylor window: `φ_D(u) := √(v*_λ(u/L)) · (ramp taper)`. -/
def phiD (ϱ : ℝ → ℝ) (lam L w : ℝ) (u : ℝ) : ℝ :=
  phiM (cosD lam L) ϱ L w u

/-- explicit window constant for `φ_D`. -/
def cDT (ϱ : ℝ → ℝ) (_lam : ℝ) : ℝ :=
  cMod ϱ 2 16

variable {ϱ : ℝ → ℝ} {lam L w : ℝ}

/-! ### pointwise facts and the `ModFactor` instance -/

theorem phiD_even (u : ℝ) : phiD ϱ lam L w (-u) = phiD ϱ lam L w u := by
  unfold phiD phiM cosD vStar
  rw [Taper.phi_even]
  norm_num [neg_div, mul_neg, Real.cos_neg]

theorem phiD_eq_zero (hϱ : TaperProfile ϱ) (hw : 0 < w) {u : ℝ} (hu : L / 2 ≤ |u|) :
    phiD ϱ lam L w u = 0 :=
  phiM_eq_zero hϱ hw hu

/-- on `|u| < 2L/3` (`0 < λ ≤ 1`, `L > 0`), `vStar lam (u / L) > 1/2`. -/
private lemma vStar_gt_half (h0 : 0 < lam) (h1 : lam ≤ 1) (hL : 0 < L) {u : ℝ}
    (hu : |u| < 2 * L / 3) : 1 / 2 < vStar lam (u / L) := by
  have hs32 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have h1' : Real.sqrt 2 * lam ≤ 3 / 2 :=
    (mul_le_mul hs32 h1 h0.le (by norm_num)).trans_eq (mul_one _)
  have h2' : |u| / L < 2 / 3 := by rw [div_lt_iff₀ hL]; linarith
  have habs : |Real.sqrt 2 * lam * (u / L)| < 1 := by
    rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt 2 * lam),
      abs_of_pos hL]
    calc Real.sqrt 2 * lam * (|u| / L) ≤ (3 / 2) * (|u| / L) :=
          mul_le_mul_of_nonneg_right h1' (by positivity)
      _ < (3 / 2) * (2 / 3) := mul_lt_mul_of_pos_left h2' (by norm_num)
      _ = 1 := by norm_num
  have harg2 : (Real.sqrt 2 * lam * (u / L)) ^ 2 < 1 := by
    rw [← sq_abs]; exact (pow_lt_pow_left₀ habs (abs_nonneg _) (by norm_num)).trans_eq (one_pow 2)
  have := Real.one_sub_sq_div_two_le_cos (x := Real.sqrt 2 * lam * (u / L))
  unfold vStar; linarith

private lemma vStar_pos_core (h0 : 0 < lam) (h1 : lam ≤ 1) {s : ℝ}
    (hs : s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) : 0 < vStar lam s := by
  have h := vStar_gt_half h0 h1 one_pos (u := s) (by
    have := abs_le.mpr ⟨hs.1, hs.2⟩; linarith)
  simpa using (by linarith : (0 : ℝ) < vStar lam (s / 1))

private lemma hasDerivAt_vStar (u : ℝ) :
    HasDerivAt (fun u : ℝ => vStar lam (u / L))
      (-(Real.sqrt 2 * lam / L) * Real.sin (Real.sqrt 2 * lam * (u / L))) u := by
  have hlin : HasDerivAt (fun u : ℝ => Real.sqrt 2 * lam * (u / L))
      (Real.sqrt 2 * lam * (1 / L)) u := by
    simpa using ((hasDerivAt_id u).div_const L).const_mul (Real.sqrt 2 * lam)
  unfold vStar
  exact ((Real.hasDerivAt_cos _).comp u hlin).congr_deriv (by ring)

private lemma hasDerivAt_vStar' (u : ℝ) :
    HasDerivAt (fun u : ℝ => -(Real.sqrt 2 * lam / L) * Real.sin (Real.sqrt 2 * lam * (u / L)))
      (-(Real.sqrt 2 * lam / L) ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) u := by
  have hlin : HasDerivAt (fun u : ℝ => Real.sqrt 2 * lam * (u / L))
      (Real.sqrt 2 * lam * (1 / L)) u := by
    simpa using ((hasDerivAt_id u).div_const L).const_mul (Real.sqrt 2 * lam)
  exact (((Real.hasDerivAt_sin _).comp u hlin).const_mul (-(Real.sqrt 2 * lam / L))).congr_deriv
    (by ring)

/-- `cosD lam L` satisfies `ModFactor` with `A = 2`, `B = 16`. -/
theorem modFactor_cosD (h0 : 0 < lam) (h1 : lam ≤ 1) (hL : 0 < L) :
    ModFactor (cosD lam L) L 2 16 := by
  set ω : ℝ := Real.sqrt 2 * lam / L with hωdef
  have hs32 : Real.sqrt 2 ≤ 3 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hω0 : 0 ≤ ω := by positivity
  have hωle : ω ≤ 2 / L := by
    rw [hωdef]; gcongr; nlinarith
  set U : Set ℝ := Ioo (-(L / 2 + L / 6)) (L / 2 + L / 6) with hUdef
  have hU_abs : ∀ u ∈ U, |u| < 2 * L / 3 := fun u hu => by
    rw [abs_lt]; constructor <;> linarith [hu.1, hu.2]
  have hUc : ∀ u ∈ U, 1 / 2 < vStar lam (u / L) := fun u hu => vStar_gt_half h0 h1 hL (hU_abs u hu)
  have hcoreU : ∀ u, |u| ≤ L / 2 → u ∈ U := fun u hu => by
    rw [hUdef, mem_Ioo]; constructor <;> linarith [neg_abs_le u, le_abs_self u]
  have hsqrt_ge : ∀ u ∈ U, 1 / 2 ≤ cosD lam L u := fun u hu => by
    unfold cosD
    rw [show (1 : ℝ) / 2 = Real.sqrt ((1 / 2) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by linarith [hUc u hu])
  have hsqrt_le : ∀ u, cosD lam L u ≤ 1 := fun u => by
    unfold cosD
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt (Real.cos_le_one _)
  set q1 : ℝ → ℝ := fun u =>
    (-(ω * Real.sin (Real.sqrt 2 * lam * (u / L)))) / (2 * cosD lam L u) with hq1def
  have hq1 : ∀ u ∈ U, HasDerivAt (cosD lam L) (q1 u) u := fun u hu => by
    have h := (hasDerivAt_vStar (lam := lam) (L := L) u).sqrt (by linarith [hUc u hu])
    refine h.congr_deriv ?_
    simp only [hq1def, hωdef, cosD]; ring
  have hq1_le : ∀ u ∈ U, |q1 u| ≤ ω := fun u hu => by
    have hden : 1 ≤ |2 * cosD lam L u| := by
      rw [abs_of_pos (by linarith [hsqrt_ge u hu])]; linarith [hsqrt_ge u hu]
    rw [hq1def, abs_div, abs_neg, abs_mul, abs_of_nonneg hω0]
    calc ω * |Real.sin (Real.sqrt 2 * lam * (u / L))| / |2 * cosD lam L u|
        ≤ ω * 1 / 1 := div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) hω0) one_pos hden
      _ = ω := by ring
  refine ⟨by norm_num, by norm_num, ?_, fun _ => Real.sqrt_nonneg _, fun u _ => hsqrt_le u,
    ?_, ⟨L / 6, by positivity, ?_⟩, ?_, ?_⟩
  · intro u; unfold cosD vStar; norm_num [neg_div, mul_neg, Real.cos_neg]
  · intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx.1
    have hy0 : 0 ≤ y := hy.1
    unfold cosD vStar
    apply Real.sqrt_le_sqrt
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) _ (by gcongr)
    have hyd : y / L ≤ 1 / 2 := by rw [div_le_iff₀ hL]; linarith [hy.2]
    calc Real.sqrt 2 * lam * (y / L) ≤ (3 / 2) * 1 * (1 / 2) :=
          mul_le_mul (mul_le_mul hs32 h1 h0.le (by norm_num)) hyd
            (by positivity) (by norm_num)
      _ ≤ π := by linarith [Real.pi_gt_three]
  · intro u hu
    have hcd : ContDiffAt ℝ 2 (fun x => vStar lam (x / L)) u := by
      unfold vStar
      exact (Real.contDiff_cos.comp (by fun_prop : ContDiff ℝ 2 fun x =>
        Real.sqrt 2 * lam * (x / L))).contDiffAt
    exact (hcd.sqrt (by linarith [hUc u hu])).contDiffWithinAt
  · intro u hu
    rw [(hq1 u (hcoreU u hu)).deriv]
    exact (hq1_le u (hcoreU u hu)).trans hωle
  · intro u hu
    have huU := hcoreU u hu
    have hEq : deriv (cosD lam L) =ᶠ[nhds u] q1 := by
      filter_upwards [isOpen_Ioo.mem_nhds huU] with v hv using (hq1 v hv).deriv
    rw [hEq.deriv_eq]
    have hden0 : 2 * cosD lam L u ≠ 0 := by linarith [hsqrt_ge u huU]
    have hnum : HasDerivAt (fun x => -(ω * Real.sin (Real.sqrt 2 * lam * (x / L))))
        (-(ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L)))) u := by
      have h := hasDerivAt_vStar' (lam := lam) (L := L) u
      simpa [hωdef, neg_mul] using h
    have hd2 : HasDerivAt q1 _ u := hnum.div ((hq1 u huU).const_mul 2) hden0
    rw [hd2.deriv, abs_div]
    have hdenge : 1 ≤ |(2 * cosD lam L u) ^ 2| := by
      rw [abs_of_pos (by nlinarith [hsqrt_ge u huU])]; nlinarith [hsqrt_ge u huU]
    have h1' : |-(ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * (2 * cosD lam L u)| ≤ 2 * ω ^ 2 := by
      have h2pos : 0 < 2 * cosD lam L u := by linarith [hsqrt_ge u huU]
      rw [abs_mul, abs_neg, abs_mul, abs_pow, abs_of_nonneg hω0, abs_of_pos h2pos]
      calc ω ^ 2 * |Real.cos _| * (2 * cosD lam L u) ≤ ω ^ 2 * 1 * (2 * 1) := by
            gcongr; exact Real.abs_cos_le_one _; exact hsqrt_le u
        _ = 2 * ω ^ 2 := by ring
    have h2' : |-(ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * (2 * q1 u)| ≤ 2 * ω ^ 2 := by
      rw [abs_mul, abs_neg, abs_mul, abs_mul, abs_of_nonneg hω0, abs_two]
      calc ω * |Real.sin _| * (2 * |q1 u|) ≤ ω * 1 * (2 * ω) := by
            gcongr; exact Real.abs_sin_le_one _; exact hq1_le u huU
        _ = 2 * ω ^ 2 := by ring
    calc |-(ω ^ 2 * Real.cos (Real.sqrt 2 * lam * (u / L))) * (2 * cosD lam L u)
            - -(ω * Real.sin (Real.sqrt 2 * lam * (u / L))) * (2 * q1 u)|
            / |(2 * cosD lam L u) ^ 2|
        ≤ (2 * ω ^ 2 + 2 * ω ^ 2) / 1 :=
          div_le_div₀ (by positivity) ((abs_sub _ _).trans (by linarith)) one_pos hdenge
      _ = 4 * ω ^ 2 := by ring
      _ ≤ 4 * (2 / L) ^ 2 := by gcongr
      _ = 16 / L ^ 2 := by ring

/-! ### moments a_D and b_D -/

private lemma cosD_sq_core (h0 : 0 < lam) (h1 : lam ≤ 1) (hL : 0 < L) {u : ℝ}
    (hu : u ∈ Icc (-(L / 2)) (L / 2)) : cosD lam L u ^ 2 = vStar lam (u / L) := by
  have h := vStar_gt_half h0 h1 hL (u := u) (by have := abs_le.mpr ⟨hu.1, hu.2⟩; linarith)
  exact Real.sq_sqrt (by linarith)

/-- a_D := L⁻¹∫φ_D²;  |a_D − a*_λ| ≤ 4w/L. -/
theorem aD_close (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) :
    |L⁻¹ * (∫ u, phiD ϱ lam L w u ^ 2) - aStar lam| ≤ 4 * w / L := by
  have hL : 0 < L := by linarith
  have h := mod_moment_close (f := cosD lam L) (v := vStar lam) (w := w) (k := 1) hϱ (by linarith)
    (by linarith) one_pos (fun u hu => cosD_sq_core h0 h1 hL hu)
    (by unfold vStar; fun_prop) (fun s _ => Real.abs_cos_le_one _)
  simp only [mul_one, pow_one] at h
  exact h.trans (div_le_div_of_nonneg_right (by linarith) hL.le)

/-- b_D := L⁻¹∫φ_D⁴;  |b_D − b*_λ| ≤ 4w/L. -/
theorem bD_close (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) :
    |L⁻¹ * (∫ u, phiD ϱ lam L w u ^ 4) - bStar lam| ≤ 4 * w / L := by
  have hL : 0 < L := by linarith
  have h := mod_moment_close (f := cosD lam L) (v := vStar lam) (w := w) (k := 2) hϱ (by linarith)
    (by linarith) two_pos (fun u hu => cosD_sq_core h0 h1 hL hu)
    (by unfold vStar; fun_prop) (fun s _ => Real.abs_cos_le_one _)
  exact h.trans (div_le_div_of_nonneg_right (by linarith) hL.le)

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
      (vStar lam (u / L) * vStar lam ((u + y) / L)) u := by
    intro u
    have hlin : HasDerivAt (fun u : ℝ => ω * (2 * u + y)) (ω * 2) u := by
      simpa using (((hasDerivAt_id u).const_mul (2 : ℝ)).add_const y).const_mul ω
    have h1 : HasDerivAt (fun u : ℝ => Real.cos (ω * y) * u / 2) (Real.cos (ω * y) / 2) u := by
      simpa using ((hasDerivAt_id u).const_mul (Real.cos (ω * y))).div_const 2
    have h2 : HasDerivAt (fun u : ℝ => Real.sin (ω * (2 * u + y)) / (4 * ω))
        (Real.cos (ω * (2 * u + y)) * (ω * 2) / (4 * ω)) u :=
      ((Real.hasDerivAt_sin (ω * (2 * u + y))).comp u hlin).div_const (4 * ω)
    refine (h1.add h2).congr_deriv ?_
    unfold vStar
    have e1 : Real.sqrt 2 * lam * (u / L) = ω * u := by rw [hωdef]; ring
    have e2 : Real.sqrt 2 * lam * ((u + y) / L) = ω * (u + y) := by rw [hωdef]; ring
    rw [e1, e2]
    have hpts : Real.cos (ω * u) * Real.cos (ω * (u + y))
        = (Real.cos (ω * y) + Real.cos (ω * (2 * u + y))) / 2 := by
      rw [show ω * y = ω * (u + y) - ω * u by ring,
        show ω * (2 * u + y) = ω * (u + y) + ω * u by ring, Real.cos_sub, Real.cos_add]
      ring
    rw [hpts]; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hH u)
    (Continuous.intervalIntegrable (by unfold vStar; fun_prop) _ _)]
  unfold Cfun; rw [← hωdef]
  rw [show ω * (2 * (L / 2 - y) + y) = ω * (L - y) by ring,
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
    rw [hωdef, show theta lam = lam / Real.sqrt 2 from rfl]
    have hs2 : (0 : ℝ) < Real.sqrt 2 := by positivity
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp; ring_nf; rw [hsq]
  set H : ℝ → ℝ := fun y => (((L * y - y ^ 2) / ω + 2 / ω ^ 3) * Real.sin (ω * y)
      + ((L - 2 * y) / ω ^ 2) * Real.cos (ω * y)) / 2
    + ((y / ω) * Real.cos (ω * (L - y)) + Real.sin (ω * (L - y)) / ω ^ 2) / (2 * ω) with hHdef
  have hH : ∀ y : ℝ, HasDerivAt H (Cfun lam L y * y) y := by
    intro y
    have hlin1 : HasDerivAt (fun y : ℝ => ω * y) ω y := by simpa using (hasDerivAt_id y).const_mul ω
    have hlin2 : HasDerivAt (fun y : ℝ => ω * (L - y)) (ω * (-1)) y :=
      ((hasDerivAt_id y).const_sub L).const_mul ω
    have hsin1 : HasDerivAt (fun y : ℝ => Real.sin (ω * y)) (Real.cos (ω * y) * ω) y :=
      (Real.hasDerivAt_sin (ω * y)).comp y hlin1
    have hcos1 : HasDerivAt (fun y : ℝ => Real.cos (ω * y)) (-Real.sin (ω * y) * ω) y :=
      (Real.hasDerivAt_cos (ω * y)).comp y hlin1
    have hsin2 : HasDerivAt (fun y : ℝ => Real.sin (ω * (L - y)))
        (Real.cos (ω * (L - y)) * (ω * (-1))) y := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (ω * (L - y))).comp y hlin2
    have hcos2 : HasDerivAt (fun y : ℝ => Real.cos (ω * (L - y)))
        (-Real.sin (ω * (L - y)) * (ω * (-1))) y := by
      simpa [Function.comp_def] using (Real.hasDerivAt_cos (ω * (L - y))).comp y hlin2
    have hp1 : HasDerivAt (fun y : ℝ => (L * y - y ^ 2) / ω + 2 / ω ^ 3)
        ((L * 1 - 2 * y) / ω) y :=
      ((((hasDerivAt_id y).const_mul L).sub (by simpa using hasDerivAt_pow 2 y)).div_const ω).add_const _
    have hp2 : HasDerivAt (fun y : ℝ => (L - 2 * y) / ω ^ 2) (-(2 * 1) / ω ^ 2) y :=
      (by simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).const_sub L :
        HasDerivAt (fun y : ℝ => L - 2 * y) (-(2 * 1)) y).div_const (ω ^ 2)
    have hp3 : HasDerivAt (fun y : ℝ => y / ω) (1 / ω) y := by simpa using (hasDerivAt_id y).div_const ω
    refine ((((hp1.mul hsin1).add (hp2.mul hcos1)).div_const 2).add
      (((hp3.mul hcos2).add (hsin2.div_const (ω ^ 2))).div_const (2 * ω))).congr_deriv ?_
    unfold Cfun; rw [← hωdef]; have hω0 : ω ≠ 0 := hωpos.ne'; field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hH y)
    (Continuous.intervalIntegrable (by unfold Cfun; rw [← hωdef]; fun_prop) _ _), hHdef]
  simp only
  rw [show ω * (0 : ℝ) = 0 by ring, show ω * (L - L) = 0 by ring, show ω * (L - 0) = ω * L by ring,
    hωL, Real.sin_zero, Real.cos_zero]
  have hωeq : ω = 2 * theta lam / L := by rw [eq_div_iff hL.ne']; exact hωL
  rw [hωeq]; field_simp; ring

/-- J_D := (2/L³)∫_0^L g_D(y)·y dy, g_D = φ_D² ⋆ φ_D² [eq:abJ];  |J_D − J*_λ| ≤ 16w/L. -/
theorem jD_close (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1) (hw : 1 ≤ w)
    (hwL : 8 * w ≤ L) :
    |2 / L ^ 3 * (∫ y in (0 : ℝ)..L, Params.autocorr (fun u => phiD ϱ lam L w u ^ 2) y * y)
      - jStar lam| ≤ 16 * w / L := by
  have hw0 : 0 < w := by linarith
  have hwL' : 2 * w ≤ L := by linarith
  have hL : 0 < L := by linarith
  have hf := modFactor_cosD h0 h1 hL
  set A : ℝ → ℝ := Params.autocorr (fun u => phiD ϱ lam L w u ^ 2) with hAdef
  have hAcont : Continuous A :=
    Taper.autocorr_continuous_of_support _ (M := L / 2)
      ((phiM_contDiff hf hϱ hw0 hwL').pow 2).continuous
      (fun u hu => by simp only [phiD, phiM_eq_zero hϱ hw0 hu, zero_pow two_ne_zero])
  have hCcont : Continuous (Cfun lam L) := by unfold Cfun; fun_prop
  have hIA : IntervalIntegrable (fun y => A y * y) volume 0 L :=
    (hAcont.mul continuous_id).intervalIntegrable 0 L
  have hIC : IntervalIntegrable (fun y => Cfun lam L y * y) volume 0 L :=
    (hCcont.mul continuous_id).intervalIntegrable 0 L
  have hsplit : ∫ y in (0 : ℝ)..L, A y * y
      = (∫ y in (0 : ℝ)..L, (A y - Cfun lam L y) * y) + ∫ y in (0 : ℝ)..L, Cfun lam L y * y := by
    have e1 : ∫ y in (0 : ℝ)..L, (A y - Cfun lam L y) * y
        = ∫ y in (0 : ℝ)..L, (A y * y - Cfun lam L y * y) :=
      intervalIntegral.integral_congr fun y _ => by ring
    rw [e1, intervalIntegral.integral_sub hIA hIC]
    ring
  have hcmp : |∫ y in (0 : ℝ)..L, (A y - Cfun lam L y) * y| ≤ 4 * w * L * L := by
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4 * w * L)
      (f := fun y => (A y - Cfun lam L y) * y) (a := 0) (b := L) fun y hy => by
        rw [Set.uIoc_of_le hL.le] at hy
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos hy.1]
        have hclose := autocorr_phiMsq_close hf hϱ hw0 hwL'
          (fun u hu => cosD_sq_core h0 h1 hL hu) (by unfold vStar; fun_prop)
          (fun s hs => (vStar_pos_core h0 h1 hs).le) (fun s _ => Real.cos_le_one _)
          hy.1.le hy.2 (integral_cos_overlap h0 hL y)
        exact mul_le_mul hclose hy.2 (by linarith [hy.1]) (by positivity)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hL] at hb
    exact hb.trans_eq (by ring)
  have hmain : 2 / L ^ 3 * ∫ y in (0 : ℝ)..L, Cfun lam L y * y = jStar lam := by
    rw [integral_Cfun_moment h0 h1 hL, jStar_closed h0 h1]; field_simp
  rw [show 2 / L ^ 3 * (∫ y in (0 : ℝ)..L, A y * y) - jStar lam
      = 2 / L ^ 3 * (∫ y in (0 : ℝ)..L, (A y - Cfun lam L y) * y) by rw [hsplit, mul_add, hmain]; ring,
    abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / L ^ 3)]
  calc 2 / L ^ 3 * |∫ y in (0 : ℝ)..L, (A y - Cfun lam L y) * y|
      ≤ 2 / L ^ 3 * (4 * w * L * L) := mul_le_mul_of_nonneg_left hcmp (by positivity)
    _ = 8 * w / L := by field_simp; ring
    _ ≤ 16 * w / L := div_le_div_of_nonneg_right (by linarith) hL.le

/-- the φ_D²-instance: g_D := autocorr(φ_D²) is C¹ with |g_D'| ≤ 2. -/
theorem gD_deriv_facts (hϱ : TaperProfile ϱ) (h0 : 0 < lam) (h1 : lam ≤ 1)
    (hw : 0 < w) (hwL : 2 * w ≤ L) :
    Differentiable ℝ (Params.autocorr (fun u => phiD ϱ lam L w u ^ 2))
      ∧ Continuous (deriv (Params.autocorr (fun u => phiD ϱ lam L w u ^ 2)))
      ∧ ∀ y : ℝ, |deriv (Params.autocorr (fun u => phiD ϱ lam L w u ^ 2)) y| ≤ 2 :=
  phiM_sq_deriv_facts (modFactor_cosD h0 h1 (by linarith)) hϱ hw hwL

end ThmD
end Zeta23
