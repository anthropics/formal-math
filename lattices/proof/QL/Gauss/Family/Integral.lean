/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Family.Quadratic
public import QL.Gauss.Continuous.Density
public import Mathlib.MeasureTheory.Measure.Tilted

/-! # Gaussian integrals as smooth functions of the form and the center

The integrand is `exp (-π e x y) • f y`, where `e x` is a polynomial of degree two in `y` whose coefficients depend on
the parameter `x`. Integrals are differentiated under the sign; the derivative of a mean is a covariance. -/

public section

namespace QL

open MeasureTheory Real Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ContDiff

variable {V X E Ω : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞} {e k m : X → V → ℝ} {x₀ : X}

variable [MeasurableSpace Ω] {μ : Measure Ω} {v : Ω → V} {f : Ω → E}

/-- Gaussian functions of all widths are integrable along `v`. -/
structure GaussFinite (μ : Measure Ω) (v : Ω → V) : Prop where
  meas : AEStronglyMeasurable v μ
  integrable : ∀ s > 0, Integrable (fun a => gaussianWeight s (v a)) μ

/-- `f` is measurable and bounded by a function of `v` of mild growth. -/
structure MildAlong (μ : Measure Ω) (v : Ω → V) (f : Ω → E) : Prop where
  meas : AEStronglyMeasurable f μ
  bound : ∃ g : V → ℝ, Mild g ∧ ∀ a, ‖f a‖ ≤ g (v a)

omit [NormedSpace ℝ V] in
theorem MildAlong.one : MildAlong μ v fun _ => (1 : ℝ) :=
  ⟨aestronglyMeasurable_const, _, .const 1, fun _ => norm_one.le⟩

omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
theorem MildAlong.of_mild {g : V → E} (hg : Mild g) (meas : AEStronglyMeasurable (fun a => g (v a)) μ) :
    MildAlong μ v fun a => g (v a) :=
  ⟨meas, _, hg.norm, fun _ => le_rfl⟩

omit [NormedSpace ℝ V] in
theorem MildAlong.smul (hv : GaussFinite μ v) (hf : MildAlong μ v f) {g : V → ℝ} (cont : Continuous g) (mild : Mild g) :
    MildAlong μ v fun a => g (v a) • f a :=
  have ⟨_, hb, le⟩ := hf.bound
  ⟨(cont.comp_aestronglyMeasurable hv.meas).smul hf.meas, _, mild.norm.mul hb,
    fun a => (norm_smul ..).trans_le (by gcongr; exact le a)⟩

omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
/-- An integrable bound that is uniform along `l`: a Gaussian function absorbs the factor of mild growth (P02, proof of
Lemma 5.7). -/
theorem GaussFinite.exists_bound {ι : Type*} {l : Filter ι} {e : ι → V → ℝ} {f : ι → Ω → E} (hv : GaussFinite μ v)
    (he : CoerciveNear l e) (hf : MildNear l v f) :
    ∃ b, Integrable b μ ∧ ∀ᶠ x in l, ∀ a, exp (-π * e x (v a)) * ‖f x a‖ ≤ b a := by
  obtain ⟨δ, hδ, C, grows⟩ := he
  obtain ⟨D, mild⟩ := hf (π * δ / 2) (by positivity)
  refine ⟨_, (hv.integrable (√(δ / 2))⁻¹ (by positivity)).const_mul (D * exp (π * C)), ?_⟩
  filter_upwards [grows, mild] with x hx hx' a
  calc _ ≤ exp (-π * (δ * ‖v a‖ ^ 2 - C)) * (D * exp (π * δ / 2 * ‖v a‖ ^ 2)) := by
        gcongr exp ?_ * ?_
        exacts [by nlinarith [hx (v a), pi_pos], hx' a]
    _ = _ := by
        rw [gaussianWeight_inv, mul_pow, sq_sqrt (half_pos hδ).le, mul_left_comm, mul_assoc D, ← exp_add, ← exp_add]
        ring_nf

omit [NormedSpace ℝ V] [NormedSpace ℝ E] in
theorem MildAlong.le {ι : Type} {l : Filter ι} (hf : MildAlong μ v f) : MildNear l v fun _ => f := fun δ hδ =>
  have ⟨_, hg, le⟩ := hf.bound
  (hg δ hδ).imp fun _ h => .of_forall fun _ a => (le a).trans ((le_abs_self _).trans (h _))

private theorem IsQuadratic.meas (he : IsQuadratic n e x₀) (hv : GaussFinite μ v) (hf : AEStronglyMeasurable f μ)
    (x : X) : AEStronglyMeasurable (fun a => exp (-π * e x (v a)) • f a) μ :=
  ((continuous_const.mul (he.continuous x)).rexp.comp_aestronglyMeasurable hv.meas).smul hf

/-- The weight `exp (-π q(y)) cos (q'(y) + θ)` for `p = (q, q')`. -/
private noncomputable def wave (θ : ℝ) (p : Quadric V × Quadric V) (y : V) : ℝ :=
  exp (-π * Quadric.eval y p.1) * cos (Quadric.eval y p.2 + θ)

/-- The derivatives in `p` of the exponent and of the phase. -/
private noncomputable def decay (y : V) : Quadric V × Quadric V →L[ℝ] ℝ := (-π • Quadric.eval y) ∘L fst ..
private noncomputable def phase (y : V) : Quadric V × Quadric V →L[ℝ] ℝ := Quadric.eval y ∘L snd ..

omit [NormedSpace ℝ V] in
theorem MildAlong.smulRight {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (hv : GaussFinite μ v)
    (hf : MildAlong μ v f) {ℓ : V → P →L[ℝ] ℝ} (cont : Continuous ℓ) (mild : Mild ℓ) :
    MildAlong μ v fun a => (ℓ (v a)).smulRight (f a) :=
  have ⟨g, hg, le⟩ := hf.bound
  ⟨(smulRightL ℝ P E).aestronglyMeasurable_comp₂ (cont.comp_aestronglyMeasurable hv.meas) hf.meas,
    _, mild.norm.mul hg, fun a => (norm_smulRight_apply ..).trans_le (by gcongr; exact le a)⟩

private theorem MildAlong.decay (hv : GaussFinite μ v) (hf : MildAlong μ v f) :
    MildAlong μ v fun a => (decay (v a)).smulRight (f a) :=
  hf.smulRight hv (by unfold QL.decay; fun_prop)
    (((Mild.const (-π)).smul Quadric.mild_eval).clm ((compL ℝ _ _ ℝ).flip (fst ℝ (Quadric V) (Quadric V))) :)

private theorem MildAlong.phase (hv : GaussFinite μ v) (hf : MildAlong μ v f) :
    MildAlong μ v fun a => (phase (v a)).smulRight (f a) :=
  hf.smulRight hv (by unfold QL.phase; fun_prop)
    (Quadric.mild_eval.clm ((compL ℝ _ _ ℝ).flip (snd ℝ (Quadric V) (Quadric V))) :)

section Wave
variable (hv : GaussFinite μ v) (hf : MildAlong μ v f)
include hv hf

private theorem meas_wave (θ : ℝ) (p : Quadric V × Quadric V) :
    AEStronglyMeasurable (fun a => wave θ p (v a) • f a) μ :=
  (Continuous.comp_aestronglyMeasurable (by unfold wave; fun_prop) hv.meas).smul hf.meas

private theorem exists_bound_wave {p : Quadric V × Quadric V} (hp : Coercive (Quadric.eval · p.1)) (θ : ℝ) :
    ∃ b, Integrable b μ ∧ ∀ᶠ p' in 𝓝 p, ∀ a, ‖wave θ p' (v a) • f a‖ ≤ b a := by
  obtain ⟨b, hb, near⟩ := hv.exists_bound hp.eventually hf.le
  refine ⟨b, hb, (continuousAt_fst.eventually near).mono fun p' hp' a => le_trans ?_ (hp' a)⟩
  grw [norm_smul, wave, norm_mul, norm_of_nonneg (exp_pos _).le, norm_eq_abs, abs_cos_le_one, mul_one]

private theorem integrable_wave {p : Quadric V × Quadric V} (hp : Coercive (Quadric.eval · p.1)) (θ : ℝ) :
    Integrable (fun a => wave θ p (v a) • f a) μ :=
  have ⟨_, hb, near⟩ := exists_bound_wave hv hf hp θ
  hb.mono' (meas_wave hv hf θ p) (.of_forall near.self_of_nhds)

private theorem hasFDerivAt_wave {p : Quadric V × Quadric V} (hp : Coercive (Quadric.eval · p.1)) (θ : ℝ) :
    HasFDerivAt (fun p => ∫ a, wave θ p (v a) • f a ∂μ)
    (∫ a, wave θ p (v a) • (decay (v a)).smulRight (f a) ∂μ +
      ∫ a, wave (θ + π / 2) p (v a) • (phase (v a)).smulRight (f a) ∂μ) p := by
  obtain ⟨b, hb, near⟩ := exists_bound_wave hv (hf.decay hv) hp θ
  obtain ⟨b', hb', near'⟩ := exists_bound_wave hv (hf.phase hv) hp (θ + π / 2)
  rw [← integral_add (integrable_wave hv (hf.decay hv) hp _) (integrable_wave hv (hf.phase hv) hp _)]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (near.and near') (.of_forall (meas_wave hv hf θ))
    (integrable_wave hv hf hp θ) ((meas_wave hv (hf.decay hv) _ p).add (meas_wave hv (hf.phase hv) _ p))
    (.of_forall fun a p' h => norm_add_le_of_le (h.1 a) (h.2 a)) (hb.add hb') (.of_forall fun a p' _ => ?_)
  convert (((decay (v a)).hasFDerivAt.exp.mul ((phase (v a)).hasFDerivAt.add_const θ).cos).smul_const (f a)) using 1
  · rfl
  refine ContinuousLinearMap.ext fun z => ?_
  simp [wave, decay, phase, ← add_assoc, cos_add_pi_div_two, smul_smul]
  module

end Wave

private theorem contDiffAt_wave (hv : GaussFinite μ v) (j : ℕ) : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Ω → E}, MildAlong μ v f → ∀ θ p, Coercive (Quadric.eval · p.1) →
      ContDiffAt ℝ j (fun p => ∫ a, wave θ p (v a) • f a ∂μ) p := by
  have near {p : Quadric V × Quadric V} (hp : Coercive (Quadric.eval · p.1)) :
      ∀ᶠ p' in 𝓝 p, Coercive (Quadric.eval · p'.1) :=
    continuousAt_fst.eventually hp.eventually.eventually
  induction j with
  | zero => exact fun hf θ p hp => contDiffAt_zero.2 ⟨_, near hp, fun p' hp' =>
      (hasFDerivAt_wave hv hf hp' θ).continuousAt.continuousWithinAt⟩
  | succ j ih => exact fun hf θ p hp => contDiffAt_succ_iff_hasFDerivAt.2 ⟨_,
      ⟨_, near hp, fun p' hp' => hasFDerivAt_wave hv hf hp' θ⟩, (ih (hf.decay hv) _ p hp).add (ih (hf.phase hv) _ p hp)⟩

namespace GaussFamily

variable (he : GaussFamily n e x₀) (hv : GaussFinite μ v) (hf : MildAlong μ v f)
include he hv hf

theorem eventually_integrable : ∀ᶠ x in 𝓝 x₀, Integrable (fun a => exp (-π * e x (v a)) • f a) μ := by
  obtain ⟨b, hb, near⟩ := hv.exists_bound he.eventually_grows hf.le
  refine near.mono fun x hx => hb.mono' (he.quadratic.meas hv hf.meas x) (.of_forall fun a => ?_)
  exact (norm_smul_of_nonneg (exp_pos _).le _).trans_le (hx a)

theorem integrable : Integrable (fun a => exp (-π * e x₀ (v a)) • f a) μ :=
  (he.eventually_integrable hv hf).self_of_nhds

omit hf in
theorem integrable_mass : Integrable (fun a => exp (-π * e x₀ (v a))) μ := by
  simpa only [smul_eq_mul, mul_one] using he.integrable hv .one

omit hf in
theorem integral_pos [NeZero μ] : 0 < ∫ a, exp (-π * e x₀ (v a)) ∂μ := integral_exp_pos (he.integrable_mass hv)

omit hf in
/-- Dominated convergence for an integrand that moves with the parameter. -/
theorem continuousAt_integral {f : X → Ω → E} (meas : ∀ x, AEStronglyMeasurable (f x) μ)
    (cont : ∀ a, ContinuousAt (f · a) x₀) (le : MildNear (𝓝 x₀) v f) :
    ContinuousAt (fun x => ∫ a, exp (-π * e x (v a)) • f x a ∂μ) x₀ := by
  obtain ⟨b, hb, near⟩ := hv.exists_bound he.eventually_grows le
  refine continuousAt_of_dominated (.of_forall fun x => he.quadratic.meas hv (meas x) x)
    (near.mono fun x hx => .of_forall fun a => (norm_smul_of_nonneg (exp_pos _).le _).trans_le (hx a)) hb
    (.of_forall fun a => .smul ?_ (cont a))
  obtain ⟨q, hq, eq⟩ := he.quadratic
  have := hq.continuousAt
  simp only [eq]
  fun_prop

theorem contDiffAt_integral_cos (hm : IsQuadratic n m x₀) (θ : ℝ) :
    ContDiffAt ℝ n (fun x => ∫ a, (exp (-π * e x (v a)) * cos (m x (v a) + θ)) • f a ∂μ) x₀ := by
  obtain ⟨⟨q, hq, eq⟩, grows⟩ := he
  obtain ⟨q', hq', eq'⟩ := hm
  have smooth : ContDiffAt ℝ ∞ (fun p => ∫ a, wave θ p (v a) • f a ∂μ) (q x₀, q' x₀) :=
    contDiffAt_infty.2 fun j => contDiffAt_wave hv j hf θ _ (funext (eq x₀) ▸ grows)
  simpa only [eq, eq'] using! (smooth.of_le (mod_cast le_top)).comp x₀ (hq.prodMk hq')

theorem contDiffAt_integral : ContDiffAt ℝ n (fun x => ∫ a, exp (-π * e x (v a)) • f a ∂μ) x₀ := by
  simpa using he.contDiffAt_integral_cos hv hf (.const (r := fun _ => 0) contDiffAt_const) 0

end GaussFamily

theorem GaussFamily.hasFDerivAt_integral_cos [CompleteSpace E] (he : GaussFamily 1 e x₀) (hv : GaussFinite μ v)
    (hf : MildAlong μ v f) (hm : IsQuadratic 1 m x₀) (θ : ℝ) {e' m' : V → X →L[ℝ] ℝ}
    (he' : ∀ y, HasFDerivAt (e · y) (e' y) x₀) (hm' : ∀ y, HasFDerivAt (m · y) (m' y) x₀) :
    HasFDerivAt (fun x => ∫ a, (exp (-π * e x (v a)) * cos (m x (v a) + θ)) • f a ∂μ)
      (∫ a, exp (-π * e x₀ (v a)) •
        (-(π * cos (m x₀ (v a) + θ)) • e' (v a) - sin (m x₀ (v a) + θ) • m' (v a)).smulRight (f a) ∂μ) x₀ := by
  obtain ⟨⟨q, hq, eq⟩, grows⟩ := he
  obtain ⟨q', hq', eq'⟩ := hm
  have grows : Coercive (Quadric.eval · (q x₀, q' x₀).1) := funext (eq x₀) ▸ grows
  have coeff := ((hq.prodMk hq').differentiableAt one_ne_zero).hasFDerivAt
  set D := fderiv ℝ (fun x => (q x, q' x)) x₀
  have exponent (y) : e' y = Quadric.eval y ∘L fst .. ∘L D := Quadric.fderiv_eq coeff.fst eq (he' y)
  have angle (y) : m' y = Quadric.eval y ∘L snd .. ∘L D := Quadric.fderiv_eq coeff.snd eq' (hm' y)
  simp only [eq, eq']
  refine ((hasFDerivAt_wave hv hf grows θ).comp x₀ coeff).congr_fderiv ?_
  rw [← integral_add (integrable_wave hv (hf.decay hv) grows _) (integrable_wave hv (hf.phase hv) grows _)]
  refine (((compL ℝ X _ E).flip D).integral_comp_comm
    ((integrable_wave hv (hf.decay hv) grows _).add (integrable_wave hv (hf.phase hv) grows _))).symm.trans ?_
  congr with a z
  simp [wave, decay, phase, ← add_assoc, cos_add_pi_div_two, exponent, angle]
  module

theorem GaussFamily.hasFDerivAt_integral [CompleteSpace E] (he : GaussFamily 1 e x₀) (hv : GaussFinite μ v)
    (hf : MildAlong μ v f) {e' : V → X →L[ℝ] ℝ} (he' : ∀ y, HasFDerivAt (e · y) (e' y) x₀) :
    HasFDerivAt (fun x => ∫ a, exp (-π * e x (v a)) • f a ∂μ)
      (∫ a, exp (-π * e x₀ (v a)) • (-π • e' (v a)).smulRight (f a) ∂μ) x₀ := by
  simpa using he.hasFDerivAt_integral_cos hv hf (.const (r := fun _ => 0) contDiffAt_const) 0 he'
    fun _ => hasFDerivAt_const ..

theorem GaussFamily.integrable_fderiv (he : GaussFamily 1 e x₀) (hv : GaussFinite μ v) (hf : MildAlong μ v f)
    {e' : V → X →L[ℝ] ℝ} (he' : ∀ y, HasFDerivAt (e · y) (e' y) x₀) :
    Integrable (fun a => exp (-π * e x₀ (v a)) • (-π • e' (v a)).smulRight (f a)) μ := by
  obtain ⟨q, hq, eq⟩ := he.quadratic
  obtain rfl : e' = fun y => Quadric.eval y ∘L fderiv ℝ q x₀ :=
    funext fun y => Quadric.fderiv_eq (hq.differentiableAt one_ne_zero).hasFDerivAt eq (he' y)
  exact he.integrable hv (hf.smulRight hv (by fun_prop)
    ((Mild.const (-π)).smul (Quadric.mild_eval.clm ((compL ℝ _ _ ℝ).flip (fderiv ℝ q x₀))) :))

section Line
variable {e k : ℝ → V → ℝ} {e' k' : V → ℝ} {t : ℝ}

variable [CompleteSpace E] (he : GaussFamily 1 e t) (hv : GaussFinite μ v) (hf : MildAlong μ v f)
  (he' : ∀ y, HasDerivAt (e · y) (e' y) t)
include he hv hf he'

theorem GaussFamily.hasDerivAt_integral : HasDerivAt (fun t => ∫ a, exp (-π * e t (v a)) • f a ∂μ)
    (-π • ∫ a, exp (-π * e t (v a)) • e' (v a) • f a ∂μ) t := by
  refine (he.hasFDerivAt_integral hv hf fun y => (he' y).hasFDerivAt).hasDerivAt.congr_deriv ?_
  rw [integral_apply (he.integrable_fderiv hv hf fun y => (he' y).hasFDerivAt), ← integral_smul]
  simp [smul_comm π, mul_smul]

/-- A factor `k t` of degree at most two may move with the parameter. -/
theorem GaussFamily.hasDerivAt_integral_mul (hk : IsQuadratic 1 k t) (hk' : ∀ y, HasDerivAt (k · y) (k' y) t) :
    HasDerivAt (fun t => ∫ a, exp (-π * e t (v a)) • k t (v a) • f a ∂μ)
      (∫ a, exp (-π * e t (v a)) • k' (v a) • f a ∂μ -
        π • ∫ a, exp (-π * e t (v a)) • e' (v a) • k t (v a) • f a ∂μ) t := by
  obtain ⟨q, hq, eq⟩ := hk
  have coeff := (hq.differentiableAt one_ne_zero).hasDerivAt
  have factor (y) : k' y = Quadric.eval y (deriv q t) := Quadric.deriv_eq coeff eq (hk' y)
  have score : IsQuadratic 0 (fun _ => e') t := he.quadratic.deriv he'
  have mild := hf.smulRight hv Quadric.continuous_eval Quadric.mild_eval
  refine (((he.hasDerivAt_integral hv mild he').clm_apply coeff).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [he.eventually_integrable hv mild] with x hx
    simp only [integral_apply hx, eq, smul_apply, smulRight_apply]
  · simp only [integral_apply (he.integrable hv mild), eq, factor, sub_eq_neg_add, smul_apply, smulRight_apply,
      neg_smul, neg_apply, integral_apply (he.integrable hv (mild.smul hv (score.continuous t) (score.mild t)))]

/-- The derivative of a mean is a covariance. -/
theorem GaussFamily.hasDerivAt_integral_tilted [NeZero μ] :
    HasDerivAt (fun t => ∫ a, f a ∂μ.tilted fun a => -π * e t (v a))
      (-π • (∫ a, e' (v a) • f a ∂μ.tilted (fun a => -π * e t (v a)) -
        (∫ a, e' (v a) ∂μ.tilted fun a => -π * e t (v a)) • ∫ a, f a ∂μ.tilted fun a => -π * e t (v a))) t := by
  have mass := he.hasDerivAt_integral hv .one he'
  have pos := he.integral_pos hv
  simp only [smul_eq_mul, mul_one] at mass
  simp only [integral_tilted, div_eq_inv_mul, mul_smul, integral_smul]
  refine ((mass.inv pos.ne').smul (he.hasDerivAt_integral hv hf he')).congr_deriv ?_
  match_scalars <;> simp [field]

end Line

theorem GaussFamily.contDiffAt_integral_tilted [NeZero μ] (he : GaussFamily n e x₀) (hv : GaussFinite μ v)
    (hf : MildAlong μ v f) : ContDiffAt ℝ n (fun x => ∫ a, f a ∂μ.tilted fun a => -π * e x (v a)) x₀ := by
  have mass := he.contDiffAt_integral hv .one
  simp only [smul_eq_mul, mul_one] at mass
  simp only [integral_tilted, div_eq_inv_mul, mul_smul, integral_smul]
  exact (mass.inv (he.integral_pos hv).ne').smul (he.contDiffAt_integral hv hf)

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F]

theorem gaussFinite_volume : GaussFinite (volume : Measure F) id :=
  ⟨aestronglyMeasurable_id, fun _ => integrable_gaussianWeight⟩

end

end QL
