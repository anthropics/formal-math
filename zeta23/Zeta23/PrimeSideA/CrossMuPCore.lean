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
  have hci (n : ℕ) : IntegrableOn
      (fun q : ℝ × ℝ => (c n).re * (Φ (q.1 - q.2) ^ 2 * u q.1 * Real.cos (q.2 * Real.log n)))
      (Icc T (2 * T) ×ˢ Icc T (2 * T)) :=
    (Mform_integrableOn (T := T) hΦ hu (show Continuous fun t : ℝ => Real.cos (t * Real.log n) by fun_prop)).const_mul _
  have hsi (n : ℕ) : IntegrableOn
      (fun q : ℝ × ℝ => (c n).im * (Φ (q.1 - q.2) ^ 2 * u q.1 * Real.sin (q.2 * Real.log n)))
      (Icc T (2 * T) ×ˢ Icc T (2 * T)) :=
    (Mform_integrableOn (T := T) hΦ hu (show Continuous fun t : ℝ => Real.sin (t * Real.log n) by fun_prop)).const_mul _
  have hadd (n : ℕ) : IntegrableOn
      (fun q : ℝ × ℝ => (c n).re * (Φ (q.1 - q.2) ^ 2 * u q.1 * Real.cos (q.2 * Real.log n))
        + (c n).im * (Φ (q.1 - q.2) ^ 2 * u q.1 * Real.sin (q.2 * Real.log n)))
      (Icc T (2 * T) ×ˢ Icc T (2 * T)) volume := (hci n).add (hsi n)
  unfold Mform
  rw [show (fun q : ℝ × ℝ => Φ (q.1 - q.2) ^ 2 * u q.1 * D q.2) = _ from funext hD,
    integral_finsetSum _ fun n _ => (hadd n).const_mul (coef n)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_const_mul, integral_add (hci n) (hsi n), integral_const_mul, integral_const_mul]

/-- Icc-set-integral = interval integral (`T ≤ 2T`). -/
lemma setIntegral_Icc_eq_intervalIntegral (hT : 0 ≤ T) (f : ℝ → ℝ) :
    ∫ x in Icc T (2 * T), f x = ∫ x in T..(2 * T), f x := by
  rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]

/-- Fubini for `𝓜` with the first variable outer:
`𝓜[u,v] = ∫_I u(τ) (∫_I Φ(τ−τ′)² v(τ′) dτ′) dτ`. -/
lemma Mform_eq_iter (hΦ : Continuous Φ) {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Mform Φ T u v
      = ∫ τ in Icc T (2 * T), u τ * ∫ τ' in Icc T (2 * T), Φ (τ - τ') ^ 2 * v τ' := by
  rw [Mform, Measure.volume_eq_prod, setIntegral_prod _ (Mform_integrableOn hΦ hu hv)]
  exact setIntegral_congr_fun measurableSet_Icc fun _ _ => by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ => by ring)

/-- `∫_S Φ(y − c)² dy ≤ ∫_ℝ Φ²` (translation invariance, `Φ² ≥ 0`). -/
lemma setIntegral_sq_shift_le' (hΦint : Integrable (fun x => Φ x ^ 2)) (S : Set ℝ) (c : ℝ) :
    ∫ y in S, Φ (y - c) ^ 2 ≤ ∫ y, Φ y ^ 2 :=
  (setIntegral_le_integral (hΦint.comp_sub_right c) (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans_eq
    (integral_sub_right_eq_self (fun y => Φ y ^ 2) c)

/-- **IBP in `τ`** (§5.4 "integrating by parts in τ"), for fixed `τ′`:
`∫_T^{2T} u(τ)(Φ²)′(τ−τ′) dτ = u(2T)Φ(2T−τ′)² − u(T)Φ(T−τ′)² − ∫_T^{2T} u′(τ)Φ(τ−τ′)² dτ`. -/
lemma outer_ibp (hΦ : ContDiff ℝ 1 Φ) {u : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (τ' : ℝ) :
    ∫ τ in T..(2 * T), u τ * deriv (fun x => Φ x ^ 2) (τ - τ')
      = u (2 * T) * Φ (2 * T - τ') ^ 2 - u T * Φ (T - τ') ^ 2
        - ∫ τ in T..(2 * T), deriv u τ * Φ (τ - τ') ^ 2 := by
  let hΨ := hΦ.pow 2
  exact intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hu.differentiable one_ne_zero x).hasDerivAt)
    (fun x _ => by simpa [Function.comp_def] using
      ((hΨ.differentiable one_ne_zero (x - τ')).hasDerivAt).comp x ((hasDerivAt_id x).sub_const τ'))
    ((hu.continuous_deriv le_rfl).intervalIntegrable _ _)
    (((hΨ.continuous_deriv le_rfl).comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)

/-- **IBP in `τ′`** (§5.4 "integrating by parts"), for fixed `τ`, `y ≠ 0` and a phase `θ`:
`∫_T^{2T} Φ(τ−τ′)² cos(τ′y+θ) dτ′ = [Φ(τ−τ′)² sin(τ′y+θ)/y]_T^{2T} + y⁻¹ ∫_T^{2T} (Φ²)′(τ−τ′) sin(τ′y+θ) dτ′`. -/
lemma inner_ibp_phase (hΦ : ContDiff ℝ 1 Φ) {y : ℝ} (hy : y ≠ 0) (θ τ : ℝ) :
    ∫ τ' in T..(2 * T), Φ (τ - τ') ^ 2 * Real.cos (τ' * y + θ)
      = (Φ (τ - 2 * T) ^ 2 * Real.sin (2 * T * y + θ) - Φ (τ - T) ^ 2 * Real.sin (T * y + θ)) / y
        + y⁻¹ * ∫ τ' in T..(2 * T), deriv (fun x => Φ x ^ 2) (τ - τ') * Real.sin (τ' * y + θ) := by
  have hΨ := hΦ.pow 2
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => by simpa [Function.comp_def] using
      ((hΨ.differentiable one_ne_zero (τ - x)).hasDerivAt).comp x ((hasDerivAt_id x).const_sub τ))
    (fun x _ => by simpa [mul_div_assoc, div_self hy] using
      ((((hasDerivAt_id x).mul_const y).add_const θ).sin).div_const y)
    (((hΨ.continuous_deriv le_rfl).comp (continuous_const.sub continuous_id)).neg.intervalIntegrable _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [Pi.neg_apply, Function.comp_apply, Pi.sub_apply, id_eq]
  rw [show (∫ x in T..(2 * T), -deriv (fun x => Φ x ^ 2) (τ - x) * (Real.sin (x * y + θ) / y))
        = -(y⁻¹ * ∫ x in T..(2 * T), deriv (fun x => Φ x ^ 2) (τ - x) * Real.sin (x * y + θ)) by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun x _ => by field_simp]
  field_simp; ring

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
  set S : ℝ := ∫ x, Φ x ^ 2
  set Ψ : ℝ → ℝ := fun x => Φ x ^ 2
  set ψ : ℝ → ℝ := deriv Ψ
  have hΨ : ContDiff ℝ 1 Ψ := hΦ.pow 2
  have hΨc := hΨ.continuous; have hψc := hΨ.continuous_deriv le_rfl
  have huc := hu.continuous; have hu'c := hu.continuous_deriv le_rfl
  have hTI : T ∈ Icc T (2 * T) := ⟨le_rfl, by linarith⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB T hTI); have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD T hTI)
  have hΨnn : ∀ x, 0 ≤ Ψ x := fun _ => sq_nonneg _
  set A : ℝ → ℝ := fun τ => Ψ (τ - 2 * T) * Real.sin (2 * T * y + θ) - Ψ (τ - T) * Real.sin (T * y + θ)
  set F : ℝ → ℝ → ℝ := fun τ τ' => u τ * ψ (τ - τ') * Real.sin (τ' * y + θ)
  have hFint : Integrable (Function.uncurry F)
      ((volume.restrict (Icc T (2 * T))).prod (volume.restrict (Icc T (2 * T)))) := by
    rw [Measure.prod_restrict]
    exact (show Continuous fun q : ℝ × ℝ => u q.1 * ψ (q.1 - q.2) * Real.sin (q.2 * y + θ) by fun_prop).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have step1 : Mform Φ T u (fun t => Real.cos (t * y + θ))
      = y⁻¹ * ((∫ τ in Icc T (2 * T), u τ * A τ) + ∫ τ in Icc T (2 * T), ∫ τ' in Icc T (2 * T), F τ τ') := by
    rw [Mform_eq_iter hΦ.continuous huc (by fun_prop)]
    have hinner (τ : ℝ) : ∫ τ' in Icc T (2 * T), Φ (τ - τ') ^ 2 * Real.cos (τ' * y + θ)
        = A τ / y + y⁻¹ * ∫ τ' in Icc T (2 * T), ψ (τ - τ') * Real.sin (τ' * y + θ) := by
      rw [setIntegral_Icc_eq_intervalIntegral hT, setIntegral_Icc_eq_intervalIntegral hT, inner_ibp_phase hΦ hy θ τ]
    have hint1 : IntegrableOn (fun τ => u τ * A τ) (Icc T (2 * T)) := Continuous.integrableOn_Icc (by dsimp only [A]; fun_prop)
    have hint2 : IntegrableOn (fun τ => ∫ τ' in Icc T (2 * T), F τ τ') (Icc T (2 * T)) := by
      simpa [IntegrableOn, Function.uncurry_def] using hFint.integral_prod_left
    have e (τ : ℝ) : u τ * (A τ / y + y⁻¹ * ∫ τ' in Icc T (2 * T), ψ (τ - τ') * Real.sin (τ' * y + θ))
        = y⁻¹ * (u τ * A τ) + y⁻¹ * ∫ τ' in Icc T (2 * T), F τ τ' := by
      rw [show (∫ τ' in Icc T (2 * T), F τ τ') = u τ * ∫ τ' in Icc T (2 * T), ψ (τ - τ') * Real.sin (τ' * y + θ) by
        rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ => by dsimp only [F]; ring)]; field_simp
    simp_rw [hinner, e]
    rw [integral_add (hint1.const_mul _) (hint2.const_mul _), integral_const_mul, integral_const_mul]; ring
  have step2 : ∫ τ in Icc T (2 * T), ∫ τ' in Icc T (2 * T), F τ τ'
      = ∫ τ' in Icc T (2 * T), Real.sin (τ' * y + θ) * (u (2 * T) * Ψ (2 * T - τ') - u T * Ψ (T - τ')
          - ∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ')) := by
    rw [integral_integral_swap hFint]
    exact setIntegral_congr_fun measurableSet_Icc fun τ' _ => by
      rw [show (fun τ => F τ τ') = fun τ => Real.sin (τ' * y + θ) * (u τ * ψ (τ - τ')) by ext _; dsimp only [F]; ring,
        integral_const_mul, setIntegral_Icc_eq_intervalIntegral hT, setIntegral_Icc_eq_intervalIntegral hT,
        outer_ibp hΦ hu τ']
  have bd1 : |∫ τ in Icc T (2 * T), u τ * A τ| ≤ 2 * B * S := by
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le
      (Continuous.integrableOn_Icc (by fun_prop) : IntegrableOn (fun τ => B * (Ψ (τ - 2 * T) + Ψ (τ - T))) _) ?_).trans ?_
    · refine ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => ?_
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (hB τ hτ) ((abs_sub _ _).trans ?_) (abs_nonneg _) hB0
      rw [abs_mul, abs_mul, abs_of_nonneg (hΨnn _), abs_of_nonneg (hΨnn _)]
      nlinarith [Real.abs_sin_le_one (2 * T * y + θ), Real.abs_sin_le_one (T * y + θ), hΨnn (τ - 2 * T), hΨnn (τ - T)]
    · rw [integral_const_mul, integral_add (Continuous.integrableOn_Icc (by fun_prop))
        (Continuous.integrableOn_Icc (by fun_prop))]
      dsimp only [Ψ, S]
      nlinarith [setIntegral_sq_shift_le' hΦint (Icc T (2 * T)) (2 * T), setIntegral_sq_shift_le' hΦint (Icc T (2 * T)) T]
  have bd2 : |∫ τ' in Icc T (2 * T), Real.sin (τ' * y + θ) * (u (2 * T) * Ψ (2 * T - τ') - u T * Ψ (T - τ')
          - ∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ'))| ≤ 2 * B * S + D * S * T := by
    refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le
      (Continuous.integrableOn_Icc (by fun_prop) :
        IntegrableOn (fun τ' => B * Ψ (2 * T - τ') + B * Ψ (T - τ') + D * S) _) ?_).trans ?_
    · refine ae_restrict_of_forall_mem measurableSet_Icc fun τ' _ => ?_
      rw [Real.norm_eq_abs, abs_mul]
      have hin : |∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ')| ≤ D * S := by
        refine (Real.norm_eq_abs _ ▸ norm_integral_le_of_norm_le
          (Continuous.integrableOn_Icc (by fun_prop) : IntegrableOn (fun τ => D * Ψ (τ - τ')) _) ?_).trans ?_
        · exact ae_restrict_of_forall_mem measurableSet_Icc fun τ hτ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hΨnn _)]
            exact mul_le_mul_of_nonneg_right (hD τ hτ) (hΨnn _)
        · rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (setIntegral_sq_shift_le' hΦint _ τ') hD0
      have hmain : |u (2 * T) * Ψ (2 * T - τ') - u T * Ψ (T - τ') - ∫ τ in Icc T (2 * T), deriv u τ * Ψ (τ - τ')|
          ≤ B * Ψ (2 * T - τ') + B * Ψ (T - τ') + D * S :=
        (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add
          (by rw [abs_mul, abs_of_nonneg (hΨnn _)]; exact mul_le_mul_of_nonneg_right (hB _ ⟨by linarith, le_rfl⟩) (hΨnn _))
          (by rw [abs_mul, abs_of_nonneg (hΨnn _)]; exact mul_le_mul_of_nonneg_right (hB _ hTI) (hΨnn _)))) hin)
      exact (mul_le_mul (Real.abs_sin_le_one _) hmain (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [integral_add, integral_add, integral_const_mul, integral_const_mul, setIntegral_const,
        Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
      · dsimp only [Ψ, S]
        nlinarith [setIntegral_sq_shift_le hΦint (Icc T (2 * T)) (2 * T), setIntegral_sq_shift_le hΦint (Icc T (2 * T)) T]
      all_goals exact Continuous.integrableOn_Icc (by fun_prop)
  rw [step1, step2, abs_mul, abs_inv, div_eq_mul_inv, mul_comm ((4 * B + D * T) * S) |y|⁻¹]
  exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (by nlinarith [bd1, bd2])) (inv_nonneg.2 (abs_nonneg _))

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
  Mform_eq_sum_of_density hΦ hu (PcDir X c) c (fun n => (1 / Real.pi) * (Real.sqrt n)⁻¹) X T fun _ => by
    unfold PcDir; rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [div_eq_mul_inv]; ring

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
  set K : ℝ := (4 * B + D * T) * S
  have hosc : ∀ n ∈ Finset.Ioc 0 ⌊X⌋₊,
      |((1 / Real.pi) * (Real.sqrt n)⁻¹)
          * ((c n).re * Mform Φ T u (fun t => Real.cos (t * Real.log n))
             + (c n).im * Mform Φ T u (fun t => Real.sin (t * Real.log n)))|
        ≤ (2 / Real.pi) * K * (‖c n‖ / (Real.sqrt n * Real.log n)) := fun n hn => by
    rcases Nat.lt_or_ge n 2 with h2 | h2
    · have hn1 : n = 1 := by have := (Finset.mem_Ioc.mp hn).1; omega
      subst hn1; simp [hc1]
    · have hy : 0 < Real.log n := Real.log_pos (by exact_mod_cast h2)
      have hMp (θ : ℝ) : |Mform Φ T u (fun t => Real.cos (t * Real.log n + θ))| ≤ K / Real.log n :=
        (by simpa [abs_of_pos hy] using abs_Mform_cos_phase_le hT hΦ hΦint hu hB hD hy.ne' θ :
          _ ≤ (4 * B + D * T) * (∫ x, Φ x ^ 2) / Real.log n).trans (by dsimp only [K]; gcongr)
      have hMc : |Mform Φ T u (fun t => Real.cos (t * Real.log n))| ≤ K / Real.log n := by simpa only [add_zero] using hMp 0
      have hsin : ∀ z : ℝ, Real.cos (z * Real.log n + -(π / 2)) = Real.sin (z * Real.log n) := fun _ => by
        rw [← sub_eq_add_neg, Real.cos_sub_pi_div_two]
      have hMs : |Mform Φ T u (fun t => Real.sin (t * Real.log n))| ≤ K / Real.log n := by simpa only [hsin] using hMp (-(π / 2))
      have h1 : |(c n).re * Mform Φ T u (fun t => Real.cos (t * Real.log n))
          + (c n).im * Mform Φ T u (fun t => Real.sin (t * Real.log n))| ≤ 2 * ‖c n‖ * (K / Real.log n) :=
        ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])).trans <|
          (add_le_add (mul_le_mul (Complex.abs_re_le_norm _) hMc (abs_nonneg _) (norm_nonneg _))
            (mul_le_mul (Complex.abs_im_le_norm _) hMs (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / Real.pi) * (Real.sqrt n)⁻¹)]
      exact (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by field_simp)
  rw [Mform_u_PcDir_eq hΦ.continuous hu.continuous]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hosc)).trans_eq <| by
    rw [← Finset.mul_sum]; dsimp only [K]; ring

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
  have hl1 : 1 ≤ p.l := hF.one_le_l; have hL : 0 < p.L := hF.L_pos
  have hD : ∀ τ ∈ Set.Icc p.T (2 * p.T), |deriv u τ| ≤ |Cd| / p.T := fun τ hτ => by
    have hτa : |τ| = τ := abs_of_nonneg (by linarith [hτ.1])
    exact (hCd τ (by linarith [hτ.1, hτa])).trans <| hτa.symm ▸
      (div_le_div_of_nonneg_right (le_abs_self _) (by linarith [hτ.1])).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) (by linarith) hτ.1)
  have hsum0 : 0 ≤ ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / (Real.sqrt n * Real.log n) :=
    Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _))
  refine (abs_Mform_u_PcDir_le (by linarith) hF.Phi_contDiff hF.Phi_sq_integrable hu
    hB hD hF.integral_Phi_sq_le (by positivity) (by positivity) hc1).trans ?_
  rw [div_mul_cancel₀ _ (by linarith : p.T ≠ 0),
    show (2 / Real.pi) * (4 * (Cμ * p.l) + |Cd|) * (2 * Real.pi * p.L) = 4 * (4 * Cμ * p.l + |Cd|) * p.L by
      field_simp; ring]
  have h2 : 4 * Cμ * p.l + |Cd| ≤ (4 * Cμ + |Cd|) * p.l := by nlinarith [abs_nonneg Cd]
  exact (by gcongr : _ ≤ 4 * ((4 * Cμ + |Cd|) * p.l) * p.L * _).trans_eq (by ring)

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
  have hT2 : 2 * Real.pi * Real.exp (|(2 : ℝ)| / p.lam) ≤ p.T := by rw [hplam]; exact (le_max_right _ _).trans hT
  have hlam0 : 0 < p.lam := hplam ▸ hlam.1
  have hL : 0 < p.L := hF.L_pos; have hl0 : 0 ≤ p.l := by linarith [hF.one_le_l]
  have hsum : ∑ n ∈ Finset.Ioc 0 ⌊p.X⌋₊, ‖c n‖ / (Real.sqrt n * Real.log n) ≤ |Cc| * Real.sqrt p.X / p.L := by
    have h := (show Real.log p.X = p.L by simp [Setting.X]) ▸ hCc p.X (Setting.le_X_of_T hlam0 hT2)
    exact (Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right (hc n)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.log_natCast_nonneg _))).trans (h.trans (by gcongr; exact le_abs_self _))
  exact (abs_Mform_u_PcDir_of_localHyps hF (Setting.one_le_T (div_nonneg (abs_nonneg _) hlam0.le) hT2)
    hu hCμ (hB p ((le_max_left _ _).trans hT)) hCd hc1).trans <|
    (by gcongr : _ ≤ 4 * (4 * Cμ + |Cd|) * p.l * p.L * (|Cc| * Real.sqrt p.X / p.L)).trans_eq (by field_simp)

end CrossMuPCore

end PrimeSide
end Zeta23
