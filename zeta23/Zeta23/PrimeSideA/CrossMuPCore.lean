/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/

import Zeta23.PrimeSideA.Basic

/-!
# Analytic core of [prop:cross] (i): the double integration by parts for `𝓜[u, cos(·y)]`

See `Zeta23/PrimeSideA/CrossMuP.lean` for the statement of [prop:cross](i) and the paper text.
-/

noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace PrimeSide

section CrossMuPCore
variable {Φ : ℝ → ℝ} {T : ℝ}

/-- Expand `𝓜[Φ, u, D]` when the density `D` is a finite cosine/sine sum with
coefficients `coef n` and character values `c n`. The ζ (`Pc`) and χ (`PXc`) versions
differ only in `D`, `coef`, and the density expansion. -/
lemma Mform_eq_sum_of_density (hΦ : Continuous Φ) {u : ℝ → ℝ} (hu : Continuous u)
    (D : ℝ → ℝ) (c : ℕ → ℂ) (coef : ℕ → ℝ) (X T : ℝ)
    (hD : ∀ q : ℝ × ℝ, Φ (q.1 - q.2) ^ 2 * u q.1 * D q.2
      = ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, coef n *
          ((c n).re * (Φ (q.1 - q.2) ^ 2 * u q.1 * Real.cos (q.2 * Real.log n))
            + (c n).im * (Φ (q.1 - q.2) ^ 2 * u q.1 * Real.sin (q.2 * Real.log n)))) :
    Mform Φ T u D
      = ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, coef n *
          ((c n).re * Mform Φ T u (fun t => Real.cos (t * Real.log n))
            + (c n).im * Mform Φ T u (fun t => Real.sin (t * Real.log n))) := by
  unfold Mform
  have h1 : (fun q : ℝ × ℝ => Φ (q.1 - q.2) ^ 2 * u q.1 * D q.2)
      = fun q => ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, coef n *
          ((c n).re * (Φ (q.1 - q.2) ^ 2 * u q.1 * Real.cos (q.2 * Real.log n))
            + (c n).im * (Φ (q.1 - q.2) ^ 2 * u q.1 * Real.sin (q.2 * Real.log n))) :=
    funext hD
  rw [h1, integral_finsetSum]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul]
    congr 1
    have i1 := (Mform_integrableOn (T := T) hΦ hu
      (show Continuous fun t : ℝ => Real.cos (t * Real.log n) by fun_prop)).const_mul ((c n).re)
    have i2 := (Mform_integrableOn (T := T) hΦ hu
      (show Continuous fun t : ℝ => Real.sin (t * Real.log n) by fun_prop)).const_mul ((c n).im)
    beta_reduce at i1 i2
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
  · intro n _
    have i1 := (Mform_integrableOn (T := T) hΦ hu
      (show Continuous fun t : ℝ => Real.cos (t * Real.log n) by fun_prop)).const_mul ((c n).re)
    have i2 := (Mform_integrableOn (T := T) hΦ hu
      (show Continuous fun t : ℝ => Real.sin (t * Real.log n) by fun_prop)).const_mul ((c n).im)
    beta_reduce at i1 i2
    exact (i1.add i2).const_mul _

/-- Icc-set-integral = interval integral (`T ≤ 2T`). -/
lemma setIntegral_Icc_eq_intervalIntegral (hT : 0 ≤ T) (f : ℝ → ℝ) :
    ∫ x in Icc T (2 * T), f x = ∫ x in T..(2 * T), f x := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

/-- Fubini for `𝓜` with the first variable outer:
`𝓜[u,v] = ∫_I u(τ) (∫_I Φ(τ−τ′)² v(τ′) dτ′) dτ`. -/
lemma Mform_eq_iter (hΦ : Continuous Φ) {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Mform Φ T u v
      = ∫ τ in Icc T (2 * T), u τ * ∫ τ' in Icc T (2 * T), Φ (τ - τ') ^ 2 * v τ' := by
  unfold Mform
  rw [Measure.volume_eq_prod, setIntegral_prod _ (Mform_integrableOn hΦ hu hv)]
  refine setIntegral_congr_fun measurableSet_Icc fun τ _ => ?_
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun τ' => by ring)

/-- `∫_S Φ(y − c)² dy ≤ ∫_ℝ Φ²` (translation invariance, `Φ² ≥ 0`). -/
lemma setIntegral_sq_shift_le' (hΦint : Integrable (fun x => Φ x ^ 2)) (S : Set ℝ) (c : ℝ) :
    ∫ y in S, Φ (y - c) ^ 2 ≤ ∫ y, Φ y ^ 2 := by
  calc ∫ y in S, Φ (y - c) ^ 2 ≤ ∫ y, Φ (y - c) ^ 2 :=
        setIntegral_le_integral (hΦint.comp_sub_right c)
          (Filter.Eventually.of_forall fun y => sq_nonneg _)
    _ = ∫ y, Φ y ^ 2 := integral_sub_right_eq_self (fun y => Φ y ^ 2) c

/-- **IBP in `τ`** (§5.4 "integrating by parts in τ"), for fixed `τ′`:
`∫_T^{2T} u(τ)(Φ²)′(τ−τ′) dτ = u(2T)Φ(2T−τ′)² − u(T)Φ(T−τ′)² − ∫_T^{2T} u′(τ)Φ(τ−τ′)² dτ`. -/
lemma outer_ibp (hΦ : ContDiff ℝ 1 Φ) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (τ' : ℝ) :
    ∫ τ in T..(2 * T), u τ * deriv (fun x => Φ x ^ 2) (τ - τ')
      = u (2 * T) * Φ (2 * T - τ') ^ 2 - u T * Φ (T - τ') ^ 2
        - ∫ τ in T..(2 * T), deriv u τ * Φ (τ - τ') ^ 2 := by
  set Ψ : ℝ → ℝ := fun x => Φ x ^ 2 with hΨdef
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.pow 2
  have hΨd : ∀ x, HasDerivAt Ψ (deriv Ψ x) x := fun x =>
    (hΨ.differentiable one_ne_zero x).hasDerivAt
  have hΨ'c : Continuous (deriv Ψ) := hΨ.continuous_deriv le_rfl
  have hud : ∀ x ∈ uIcc T (2 * T), HasDerivAt u (deriv u x) x := fun x _ =>
    (hu.differentiable one_ne_zero x).hasDerivAt
  have hu'c : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hv : ∀ x ∈ uIcc T (2 * T), HasDerivAt (fun τ => Ψ (τ - τ')) (deriv Ψ (x - τ')) x := by
    intro x _
    have h := (hΨd (x - τ')).comp x ((hasDerivAt_id x).sub_const τ')
    simpa [Function.comp_def] using h
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hud hv
    (hu'c.intervalIntegrable _ _)
    ((hΨ'c.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
  simp only [hΨdef] at hibp ⊢
  rw [hibp]

/-- **IBP in `τ′`** (§5.4 "integrating by parts"), for fixed `τ`, `y ≠ 0` and a phase `θ`:
`∫_T^{2T} Φ(τ−τ′)² cos(τ′y+θ) dτ′ = [Φ(τ−τ′)² sin(τ′y+θ)/y]_T^{2T} + y⁻¹ ∫_T^{2T} (Φ²)′(τ−τ′) sin(τ′y+θ) dτ′`. -/
lemma inner_ibp_phase (hΦ : ContDiff ℝ 1 Φ) {y : ℝ} (hy : y ≠ 0) (θ τ : ℝ) :
    ∫ τ' in T..(2 * T), Φ (τ - τ') ^ 2 * Real.cos (τ' * y + θ)
      = (Φ (τ - 2 * T) ^ 2 * Real.sin (2 * T * y + θ) - Φ (τ - T) ^ 2 * Real.sin (T * y + θ)) / y
        + y⁻¹ * ∫ τ' in T..(2 * T), deriv (fun x => Φ x ^ 2) (τ - τ') * Real.sin (τ' * y + θ) := by
  set Ψ : ℝ → ℝ := fun x => Φ x ^ 2 with hΨdef
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.pow 2
  have hΨd : ∀ x, HasDerivAt Ψ (deriv Ψ x) x := fun x =>
    (hΨ.differentiable one_ne_zero x).hasDerivAt
  have hΨ'c : Continuous (deriv Ψ) := hΨ.continuous_deriv le_rfl
  have hu : ∀ x ∈ Set.uIcc T (2 * T), HasDerivAt (fun τ' => Ψ (τ - τ')) (-deriv Ψ (τ - x)) x := by
    intro x _
    have h := (hΨd (τ - x)).comp x ((hasDerivAt_id x).const_sub τ)
    simpa [Function.comp_def] using h
  have hv : ∀ x ∈ Set.uIcc T (2 * T),
      HasDerivAt (fun τ' => Real.sin (τ' * y + θ) / y) (Real.cos (x * y + θ)) x := by
    intro x _
    have h := ((((hasDerivAt_id x).mul_const y).add_const θ).sin).div_const y
    simpa [mul_div_assoc, div_self hy] using h
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    ((hΨ'c.comp (continuous_const.sub continuous_id)).neg.intervalIntegrable _ _)
    ((Real.continuous_cos.comp ((continuous_id.mul continuous_const).add
      continuous_const)).intervalIntegrable _ _)
  simp only [hΨdef] at hibp ⊢
  rw [hibp]
  have e : ∫ x in T..(2 * T), -deriv (fun x => Φ x ^ 2) (τ - x) * (Real.sin (x * y + θ) / y)
      = -(y⁻¹ * ∫ x in T..(2 * T), deriv (fun x => Φ x ^ 2) (τ - x) * Real.sin (x * y + θ)) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
    congr 1; ext x; field_simp
  rw [e]
  field_simp
  ring

/-- **The oscillatory bound** (§5.4: "`|∫_I m(τ′)cos(τ′y)dτ′| ≤ (2 sup|m| + ∫_I|m′|)/y`"), in the explicit,
phase-shifted form: if `Φ, u ∈ C¹`, `|u| ≤ B` and `|u′| ≤ D` on `I = [T,2T]`, `T ≥ 0`, `y ≠ 0`, then for every
phase `θ`, `|𝓜[u, cos(·y + θ)]| ≤ (4B + D·T)·(∫_ℝ Φ²)/|y|` (covers `sin` at `θ = −π/2`; used for the
complex-coefficient prime sums of Theorem E, where `Re(c·e^{−iτy}) = ‖c‖·cos(τy − arg c)`; the case `θ = 0` is
`abs_Mform_cos_le` below). -/
theorem abs_Mform_cos_phase_le (hT : 0 ≤ T) (hΦ : ContDiff ℝ 1 Φ)
    (hΦint : Integrable (fun x => Φ x ^ 2)) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {B D : ℝ}
    (hB : ∀ τ ∈ Set.Icc T (2 * T), |u τ| ≤ B) (hD : ∀ τ ∈ Set.Icc T (2 * T), |deriv u τ| ≤ D)
    {y : ℝ} (hy : y ≠ 0) (θ : ℝ) :
    |Mform Φ T u (fun t => Real.cos (t * y + θ))| ≤ (4 * B + D * T) * (∫ x, Φ x ^ 2) / |y| := by

  -- notation
  set S : ℝ := ∫ x, Φ x ^ 2 with hS
  set Ψ : ℝ → ℝ := fun x => Φ x ^ 2 with hΨdef
  set ψ : ℝ → ℝ := deriv Ψ with hψdef
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.pow 2
  have hΦc : Continuous Φ := hΦ.continuous
  have hΨc : Continuous Ψ := hΨ.continuous
  have hψc : Continuous ψ := hΨ.continuous_deriv le_rfl
  have huc : Continuous u := hu.continuous
  have hu'c : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hIm : MeasurableSet (Icc T (2 * T)) := measurableSet_Icc
  have hTI : T ∈ Icc T (2 * T) := ⟨le_rfl, by linarith⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB T hTI)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD T hTI)
  have hS0 : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
  have hΨnn : ∀ x, 0 ≤ Ψ x := fun x => sq_nonneg _
  have hvol : volume.real (Icc T (2 * T)) = T := by
    rw [Real.volume_real_Icc, max_eq_left (by linarith)]; ring
  -- the pieces
  set A : ℝ → ℝ := fun τ => Ψ (τ - 2 * T) * Real.sin (2 * T * y + θ) - Ψ (τ - T) * Real.sin (T * y + θ)
    with hAdef
  set F : ℝ → ℝ → ℝ := fun τ τ' => u τ * ψ (τ - τ') * Real.sin (τ' * y + θ) with hFdef
  have hFc : Continuous (Function.uncurry F) := by
    show Continuous (fun q : ℝ × ℝ => u q.1 * ψ (q.1 - q.2) * Real.sin (q.2 * y + θ))
    fun_prop
  have hFint : Integrable (Function.uncurry F) ((volume.restrict (Icc T (2 * T))).prod (volume.restrict (Icc T (2 * T)))) := by
    rw [Measure.prod_restrict]
    exact (hFc.continuousOn).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  -- Step 1: Fubini + inner IBP:  M = y⁻¹ (∫_I u A + ∫_I ∫_I F)
  have step1 : Mform Φ T u (fun t => Real.cos (t * y + θ))
      = y⁻¹ * ((∫ τ in Icc T (2 * T), u τ * A τ) + ∫ τ in Icc T (2 * T), ∫ τ' in Icc T (2 * T), F τ τ') := by
    rw [Mform_eq_iter hΦc huc (by fun_prop)]
    have hinner : ∀ τ, ∫ τ' in Icc T (2 * T), Φ (τ - τ') ^ 2 * Real.cos (τ' * y + θ)
        = A τ / y + y⁻¹ * ∫ τ' in Icc T (2 * T), ψ (τ - τ') * Real.sin (τ' * y + θ) := by
      intro τ
      rw [setIntegral_Icc_eq_intervalIntegral hT, setIntegral_Icc_eq_intervalIntegral hT,
        inner_ibp_phase hΦ hy θ τ]
    simp_rw [hinner]
    have hint1 : IntegrableOn (fun τ => u τ * A τ) (Icc T (2 * T)) := by
      apply Continuous.integrableOn_Icc; simp only [hAdef]; fun_prop
    have hint2 : IntegrableOn (fun τ => ∫ τ' in Icc T (2 * T), F τ τ') (Icc T (2 * T)) := by
      have := hFint.integral_prod_left
      simpa [IntegrableOn, Function.uncurry_def] using this
    have e : ∀ τ, u τ * (A τ / y + y⁻¹ * ∫ τ' in Icc T (2 * T), ψ (τ - τ') * Real.sin (τ' * y + θ))
        = y⁻¹ * (u τ * A τ) + y⁻¹ * ∫ τ' in Icc T (2 * T), F τ τ' := by
      intro τ
      have hF' : ∫ τ' in Icc T (2 * T), F τ τ'
          = u τ * ∫ τ' in Icc T (2 * T), ψ (τ - τ') * Real.sin (τ' * y + θ) := by
        rw [← integral_const_mul]
        congr 1; ext τ'; simp only [hFdef]; ring
      rw [hF']; field_simp
    simp_rw [e]
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul,
      integral_const_mul]
    ring
  -- Step 2: swap + outer IBP:  ∫_I ∫_I F = ∫_I sin(τ'y) (u(2T)Ψ(2T-τ') - u(T)Ψ(T-τ') - ∫_I u'Ψ(τ-τ'))
  have step2 : ∫ τ in Icc T (2 * T), ∫ τ' in Icc T (2 * T), F τ τ'
      = ∫ τ' in Icc T (2 * T), Real.sin (τ' * y + θ) * (u (2 * T) * Ψ (2 * T - τ') - u T * Ψ (T - τ')
          - ∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ')) := by
    rw [integral_integral_swap hFint]
    refine setIntegral_congr_fun hIm fun τ' _ => ?_
    have : (fun τ => F τ τ') = fun τ => Real.sin (τ' * y + θ) * (u τ * ψ (τ - τ')) := by
      ext τ; simp only [hFdef]; ring
    rw [this, integral_const_mul]
    congr 1
    rw [setIntegral_Icc_eq_intervalIntegral hT, setIntegral_Icc_eq_intervalIntegral hT]
    exact outer_ibp hΦ hu τ'
  -- Step 3: bounds
  have bd1 : |∫ τ in Icc T (2 * T), u τ * A τ| ≤ 2 * B * S := by
    have hg : IntegrableOn (fun τ => B * (Ψ (τ - 2 * T) + Ψ (τ - T))) (Icc T (2 * T)) := by
      apply Continuous.integrableOn_Icc; fun_prop
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le hg ?_).trans ?_
    · refine ae_restrict_of_forall_mem hIm fun τ hτ => ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hB τ hτ) ?_ (abs_nonneg _) hB0
      simp only [hAdef]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (hΨnn _), abs_of_nonneg (hΨnn _)]
      nlinarith [Real.abs_sin_le_one (2 * T * y + θ), Real.abs_sin_le_one (T * y + θ), hΨnn (τ - 2 * T),
        hΨnn (τ - T), abs_nonneg (Real.sin (2 * T * y + θ)), abs_nonneg (Real.sin (T * y + θ))]
    · have i1 : IntegrableOn (fun τ => Ψ (τ - 2 * T)) (Icc T (2 * T)) := by
        apply Continuous.integrableOn_Icc; fun_prop
      have i2 : IntegrableOn (fun τ => Ψ (τ - T)) (Icc T (2 * T)) := by
        apply Continuous.integrableOn_Icc; fun_prop
      rw [integral_const_mul, integral_add i1 i2]
      have h1 := setIntegral_sq_shift_le' hΦint (Icc T (2 * T)) (2 * T)
      have h2 := setIntegral_sq_shift_le' hΦint (Icc T (2 * T)) T
      simp only [hΨdef] at h1 h2 ⊢
      nlinarith
  have bd2 : |∫ τ' in Icc T (2 * T), Real.sin (τ' * y + θ) * (u (2 * T) * Ψ (2 * T - τ') - u T * Ψ (T - τ')
          - ∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ'))| ≤ 2 * B * S + D * S * T := by
    have h2T : (2 * T) ∈ Icc T (2 * T) := ⟨by linarith, le_rfl⟩
    have hg : IntegrableOn (fun τ' => B * Ψ (2 * T - τ') + B * Ψ (T - τ') + D * S) (Icc T (2 * T)) := by
      apply Continuous.integrableOn_Icc; fun_prop
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le hg ?_).trans ?_
    · refine ae_restrict_of_forall_mem hIm fun τ' hτ' => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hsin := Real.abs_sin_le_one (τ' * y + θ)
      have hin : |∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ')| ≤ D * S := by
        have hg' : IntegrableOn (fun τ => D * Ψ (τ - τ')) (Icc T (2 * T)) := by
          apply Continuous.integrableOn_Icc; fun_prop
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le hg' ?_).trans ?_
        · refine ae_restrict_of_forall_mem hIm fun τ hτ => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΨnn _)]
          exact mul_le_mul_of_nonneg_right (hD τ hτ) (hΨnn _)
        · rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left (setIntegral_sq_shift_le' hΦint (Icc T (2 * T)) τ') hD0
      have hmain : |u (2 * T) * Ψ (2 * T - τ') - u T * Ψ (T - τ') - ∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ')|
          ≤ B * Ψ (2 * T - τ') + B * Ψ (T - τ') + D * S := by
        refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) hin)
        · rw [abs_mul, abs_of_nonneg (hΨnn _)]
          exact mul_le_mul_of_nonneg_right (hB _ h2T) (hΨnn _)
        · rw [abs_mul, abs_of_nonneg (hΨnn _)]
          exact mul_le_mul_of_nonneg_right (hB _ hTI) (hΨnn _)
      calc |Real.sin (τ' * y + θ)| * |u (2 * T) * Ψ (2 * T - τ') - u T * Ψ (T - τ')
              - ∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ')|
          ≤ 1 * (B * Ψ (2 * T - τ') + B * Ψ (T - τ') + D * S) :=
            mul_le_mul hsin hmain (abs_nonneg _) zero_le_one
        _ = _ := one_mul _
    · rw [integral_add, integral_add, integral_const_mul, integral_const_mul, setIntegral_const,
        hvol, smul_eq_mul]
      · have h1 := setIntegral_sq_shift_le hΦint (Icc T (2 * T)) (2 * T)
        have h2 := setIntegral_sq_shift_le hΦint (Icc T (2 * T)) T
        simp only [hΨdef] at h1 h2 ⊢
        nlinarith
      all_goals { apply Continuous.integrableOn_Icc; fun_prop }
  -- conclude
  rw [step1, step2, abs_mul, abs_inv]
  rw [div_eq_mul_inv, mul_comm ((4 * B + D * T) * S) |y|⁻¹]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (abs_nonneg _))
  refine (abs_add_le _ _).trans ?_
  nlinarith [bd1, bd2]

/-- **The oscillatory bound** (§5.4: "`|∫_I m(τ′)cos(τ′y)dτ′| ≤ (2 sup|m| + ∫_I|m′|)/y`"), here in
the explicit form: if `Φ, u ∈ C¹`, `|u| ≤ B` and `|u′| ≤ D` on `I = [T,2T]`, `T ≥ 0`, `y ≠ 0`, then
`|𝓜[u, cos(·y)]| ≤ (4B + D·T)·(∫_ℝ Φ²)/|y|` — the case `θ = 0` of `abs_Mform_cos_phase_le`. -/
theorem abs_Mform_cos_le (hT : 0 ≤ T) (hΦ : ContDiff ℝ 1 Φ)
    (hΦint : Integrable (fun x => Φ x ^ 2)) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {B D : ℝ}
    (hB : ∀ τ ∈ Icc T (2 * T), |u τ| ≤ B) (hD : ∀ τ ∈ Icc T (2 * T), |deriv u τ| ≤ D)
    {y : ℝ} (hy : y ≠ 0) :
    |Mform Φ T u (fun t => Real.cos (t * y))| ≤ (4 * B + D * T) * (∫ x, Φ x ^ 2) / |y| := by
  simpa only [add_zero] using abs_Mform_cos_phase_le hT hΦ hΦint hu hB hD hy 0

/-- `𝓜[u, PcDir X c]` as the finite cos/sin-split sum. -/
lemma Mform_u_PcDir_eq {Φ u : ℝ → ℝ} (hΦ : Continuous Φ) (hu : Continuous u)
    (c : ℕ → ℂ) (X T : ℝ) :
    Mform Φ T u (PcDir X c)
      = ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, ((1 / Real.pi) * (Real.sqrt n)⁻¹)
          * ((c n).re * Mform Φ T u (fun t => Real.cos (t * Real.log n))
             + (c n).im * Mform Φ T u (fun t => Real.sin (t * Real.log n))) :=
  Mform_eq_sum_of_density hΦ hu (PcDir X c) c
    (fun n => (1 / Real.pi) * (Real.sqrt n)⁻¹) X T
    (by
      intro q; unfold PcDir; rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ => by rw [div_eq_mul_inv]; ring)

/-- **Unified `[prop:cross](i)` bound for `𝓜[u, PcDir X c]`**: given `Φ, u ∈ C¹` with
`|u| ≤ B`, `|u'| ≤ D` on `[T, 2T]`, `∫ Φ² ≤ S`, and `c 1 = 0`,
`|𝓜[u, PcDir X c]| ≤ (2/π) · (4B + DT) · S · Σ_{n≤X} ‖c n‖ / (√n log n)`. -/
theorem abs_Mform_u_PcDir_le {Φ u : ℝ → ℝ} {T X B D S : ℝ} {c : ℕ → ℂ}
    (hT : 0 ≤ T) (hΦ : ContDiff ℝ 1 Φ) (hΦint : Integrable (fun x => Φ x ^ 2))
    (hu : ContDiff ℝ 1 u)
    (hB : ∀ τ ∈ Icc T (2 * T), |u τ| ≤ B) (hD : ∀ τ ∈ Icc T (2 * T), |deriv u τ| ≤ D)
    (hS : ∫ x, Φ x ^ 2 ≤ S) (hB0 : 0 ≤ B) (hD0 : 0 ≤ D) (hc1 : c 1 = 0) :
    |Mform Φ T u (PcDir X c)|
      ≤ (2 / Real.pi) * (4 * B + D * T) * S
          * ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, ‖c n‖ / (Real.sqrt n * Real.log n) := by
  set IΦ := ∫ x, Φ x ^ 2 with hIΦdef
  have hIΦ0 : 0 ≤ IΦ := integral_nonneg fun x => sq_nonneg _
  have hS0 : 0 ≤ S := hIΦ0.trans hS
  set K : ℝ := (4 * B + D * T) * S
  have hK0 : 0 ≤ K := by positivity
  have hosc : ∀ n ∈ Finset.Ioc 0 ⌊X⌋₊,
      |((1 / Real.pi) * (Real.sqrt n)⁻¹)
          * ((c n).re * Mform Φ T u (fun t => Real.cos (t * Real.log n))
             + (c n).im * Mform Φ T u (fun t => Real.sin (t * Real.log n)))|
        ≤ (2 / Real.pi) * K * (‖c n‖ / (Real.sqrt n * Real.log n)) := by
    intro n hn
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have hn1 : n = 1 := by have := (Finset.mem_Ioc.mp hn).1; omega
      subst hn1; simp [hc1]
    · have hy : 0 < Real.log n := Real.log_pos (by exact_mod_cast h2)
      have hMc := abs_Mform_cos_le hT hΦ hΦint hu hB hD hy.ne'
      rw [abs_of_pos hy] at hMc
      have hsin_eq : Mform Φ T u (fun t => Real.sin (t * Real.log n))
          = Mform Φ T u (fun t => Real.cos (t * Real.log n + -(π / 2))) := by
        unfold Mform
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only []
        rw [show z.2 * Real.log n + -(π / 2) = z.2 * Real.log n - π / 2 by ring,
          Real.cos_sub_pi_div_two]
      have hMs := abs_Mform_cos_phase_le hT hΦ hΦint hu hB hD hy.ne' (-(π / 2))
      rw [abs_of_pos hy, ← hsin_eq] at hMs
      have hKI : (4 * B + D * T) * IΦ / Real.log n ≤ K / Real.log n := by
        dsimp only [K]; gcongr
      have h1 : |(c n).re * Mform Φ T u (fun t => Real.cos (t * Real.log n))
          + (c n).im * Mform Φ T u (fun t => Real.sin (t * Real.log n))|
          ≤ 2 * ‖c n‖ * (K / Real.log n) := by
        calc _ ≤ |(c n).re| * |Mform Φ T u (fun t => Real.cos (t * Real.log n))|
              + |(c n).im| * |Mform Φ T u (fun t => Real.sin (t * Real.log n))| :=
                (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ ‖c n‖ * (K / Real.log n) + ‖c n‖ * (K / Real.log n) :=
              add_le_add
                (mul_le_mul (Complex.abs_re_le_norm _) (hMc.trans hKI) (abs_nonneg _) (norm_nonneg _))
                (mul_le_mul (Complex.abs_im_le_norm _) (hMs.trans hKI) (abs_nonneg _) (norm_nonneg _))
          _ = 2 * ‖c n‖ * (K / Real.log n) := by ring
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / Real.pi) * (Real.sqrt n)⁻¹)]
      calc (1 / Real.pi) * (Real.sqrt n)⁻¹ * |_|
          ≤ (1 / Real.pi) * (Real.sqrt n)⁻¹ * (2 * ‖c n‖ * (K / Real.log n)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 / Real.pi) * K * (‖c n‖ / (Real.sqrt n * Real.log n)) := by field_simp
  rw [Mform_u_PcDir_eq hΦ.continuous hu.continuous]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hosc).trans ?_)
  rw [← Finset.mul_sum]
  exact le_of_eq (by dsimp only [K]; ring)

/-- **Unified cross-term `𝓜[u, P_c]` bound** for `LocalHypsCore`:
given `u ∈ C¹` with `|u| ≤ Cμ · l` on `[T, 2T]` and `|u'| ≤ Cd / |τ|` on `|τ| ≥ 1`, and any
`c : ℕ → ℂ` with `c 1 = 0`,
`|𝓜[u, PcDir p.X c]| ≤ 4 * (4 * Cμ + |Cd|) * p.l * p.L * Σ_{n ≤ X} ‖c n‖ / (√n · log n)`. -/
theorem abs_Mform_u_PcDir_of_localHyps {cϱ : ℝ} {p : Setting} {F : LocalFun}
    (hF : LocalHypsCore cϱ p F) (hT1 : 1 ≤ p.T)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {Cμ Cd : ℝ} (hCμ : 0 ≤ Cμ)
    (hB : ∀ τ ∈ Set.Icc p.T (2 * p.T), |u τ| ≤ Cμ * p.l)
    (hCd : ∀ τ : ℝ, 1 ≤ |τ| → |deriv u τ| ≤ Cd / |τ|)
    {c : ℕ → ℂ} (hc1 : c 1 = 0) :
    |Mform F.Phi p.T u (PcDir p.X c)|
      ≤ 4 * (4 * Cμ + |Cd|) * p.l * p.L
        * ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / (Real.sqrt n * Real.log n) := by
  have hl1 : 1 ≤ p.l := hF.one_le_l
  have hL : 0 < p.L := hF.L_pos
  have hTne : p.T ≠ 0 := by linarith
  have hD : ∀ τ ∈ Set.Icc p.T (2 * p.T), |deriv u τ| ≤ |Cd| / p.T := fun τ hτ => by
    have hτ1 : 1 ≤ |τ| := by rw [abs_of_nonneg (by linarith [hτ.1])]; linarith [hτ.1]
    refine (hCd τ hτ1).trans ?_
    rw [abs_of_nonneg (by linarith [hτ.1])]
    exact (div_le_div_of_nonneg_right (le_abs_self _) (by linarith [hτ.1])).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hτ.1)
  have hsum0 : 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / (Real.sqrt n * Real.log n) :=
    Finset.sum_nonneg fun n _ => div_nonneg (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _))
  refine (abs_Mform_u_PcDir_le (by linarith) hF.Phi_contDiff hF.Phi_sq_integrable hu
    hB hD hF.integral_Phi_sq_le (by positivity) (by positivity) hc1).trans ?_
  rw [div_mul_cancel₀ _ hTne]
  have h1 : (2 / Real.pi) * (4 * (Cμ * p.l) + |Cd|) * (2 * Real.pi * p.L)
      = 4 * (4 * Cμ * p.l + |Cd|) * p.L := by field_simp; ring
  rw [h1]
  have h2 : 4 * Cμ * p.l + |Cd| ≤ (4 * Cμ + |Cd|) * p.l := by nlinarith [abs_nonneg Cd]
  calc 4 * (4 * Cμ * p.l + |Cd|) * p.L * _
      ≤ 4 * ((4 * Cμ + |Cd|) * p.l) * p.L * _ := by gcongr
    _ = _ := by ring

/-- Chebyshev specialization of `abs_Mform_u_PcDir_of_localHyps` when `∀ n, ‖c n‖ ≤ Λ n`:
`|𝓜[u, PcDir p.X c]| ≤ C · l · √X` eventually (shared by `CrossMuP` and `CrossMuPChi`). -/
theorem abs_Mform_u_PcDir_eventually {cϱ lam : ℝ} (hcheb : Zeta23.ChebyshevMertens)
    (hlam : 0 < lam ∧ lam ≤ 1)
    {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) {Cμ T₁ Cd : ℝ} (hCμ : 0 ≤ Cμ)
    (hB : ∀ p : Setting, T₁ ≤ p.T → ∀ τ ∈ Set.Icc p.T (2 * p.T), |u τ| ≤ Cμ * p.l)
    (hCd : ∀ τ : ℝ, 1 ≤ |τ| → |deriv u τ| ≤ Cd / |τ|)
    {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ Λ n) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T u (PcDir p.X c)| ≤ C * (p.l * Real.sqrt p.X)) := by
  obtain ⟨Cc, hCc⟩ := hcheb.cheb1c
  have hc1 : c 1 = 0 := norm_le_zero_iff.mp (by simpa using hc 1)
  refine ⟨4 * (4 * Cμ + |Cd|) * |Cc|, max T₁ (2 * Real.pi * Real.exp (|(2 : ℝ)| / lam)),
    fun p F hplam hT hF => ?_⟩
  have hT2 : 2 * Real.pi * Real.exp (|(2 : ℝ)| / p.lam) ≤ p.T := by
    rw [hplam]; exact (le_max_right _ _).trans hT
  have hlam0 : 0 < p.lam := hplam ▸ hlam.1
  have hT1 : 1 ≤ p.T := Setting.one_le_T (div_nonneg (abs_nonneg _) hlam0.le) hT2
  have hX2 : 2 ≤ p.X := Setting.le_X_of_T hlam0 hT2
  have hL : 0 < p.L := hF.L_pos
  have hsum : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / (Real.sqrt n * Real.log n)
      ≤ |Cc| * Real.sqrt p.X / p.L := by
    have hle : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / (Real.sqrt n * Real.log n)
        ≤ ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, (Λ n : ℝ) / (Real.sqrt n * Real.log n) :=
      Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (hc n)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _))
    have h := hCc p.X hX2
    rw [show Real.log p.X = p.L by simp [Setting.X]] at h
    exact hle.trans (h.trans (by gcongr; exact le_abs_self _))
  refine (abs_Mform_u_PcDir_of_localHyps hF hT1 hu hCμ
    (hB p ((le_max_left _ _).trans hT)) hCd hc1).trans ?_
  have hl0 : 0 ≤ p.l := by linarith [hF.one_le_l]
  calc 4 * (4 * Cμ + |Cd|) * p.l * p.L * _
      ≤ 4 * (4 * Cμ + |Cd|) * p.l * p.L * (|Cc| * Real.sqrt p.X / p.L) := by gcongr
    _ = 4 * (4 * Cμ + |Cd|) * |Cc| * (p.l * Real.sqrt p.X) := by field_simp

end CrossMuPCore

end PrimeSide
end Zeta23
