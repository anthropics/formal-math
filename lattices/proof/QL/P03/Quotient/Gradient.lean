/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P03.Quotient.Accept
import Mathlib.Probability.Distributions.Gaussian.Fernique
import QL.Num.Logs.Basic
import QL.Analysis.Measure.Integrable
import QL.Gauss.Family.Sum
public import QL.LinAlg.Positive.RankOne
public import QL.LinAlg.Positive.Potential
import QL.LinAlg.Euclid.Norm

/-! # Paper 3, Sections 7 and 8.2: rank-one updates of the covariance, systems of gradients -/

public section

namespace QL.P03

open P02 Euclid MeasureTheory Module Real
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section
variable {F f : V → ℝ} {b : ℝ}

/-! ## The gradient of a Gaussian convolution -/

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

private theorem integrable_id : Integrable (fun x : V => x) (gaussianMeasure V 1) :=
  ProbabilityTheory.IsGaussian.integrable_fun_id

private theorem integrable_smul (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) :
    Integrable (fun ξ => F ξ • ξ) (gaussianMeasure V 1) :=
  integrable_id.bdd_smul b hF.aestronglyMeasurable (.of_forall hb)

/-- `F_1(x) = ∫ F(y) e^(-π ‖y - x‖²) dy` -/
private theorem smooth_one_eq : smooth 1 F = fun x => ∫ y, exp (-π * ‖y + -x‖ ^ 2) • F y := by
  ext x
  simp [smooth, integral_add_gaussianMeasure, gaussianWeight_one]

/-- Differentiation under the integral; the gradient of `e^(-π ‖y - x‖²)` in `x` is `2π (y - x) e^(-π ‖y - x‖²)`. -/
private theorem grad1_eq (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) :
    grad1 F = (2 * π) • ∫ ξ, F ξ • ξ ∂gaussianMeasure V 1 := by
  have exponent (y : V) : HasFDerivAt (fun x => ‖y + -x‖ ^ 2) (innerSL ℝ ((-2 : ℝ) • (y - 0))) 0 :=
    ((hasFDerivAt_id 0).neg.const_add y).norm_sq.congr_fderiv (by ext; simp)
  have kernel (y : V) : exp (-π * ‖y + -0‖ ^ 2) • (-π • innerSL ℝ ((-2 : ℝ) • (y - 0))).smulRight (F y) =
      F y • innerSL ℝ ((2 * π * exp (-π * ‖y - 0‖ ^ 2)) • (y - 0)) := by
    ext
    simp
    ring
  have under := (GaussFamily.normSq (A := fun _ => .id ℝ V) (c := fun x : V => -x) (x₀ := 0) contDiffAt_const
    contDiffAt_id.neg Function.injective_id).hasFDerivAt_integral gaussFinite_volume
      (.of_mild (.of_bound hb) hF.aestronglyMeasurable) exponent
  simp only [ContinuousLinearMap.id_apply, id, kernel] at under
  rw [grad1, smooth_one_eq, gradient, under.fderiv, LinearIsometryEquiv.symm_apply_eq, integral_gaussianMeasure_one,
    ← integral_smul]
  refine Eq.trans ?_ (LinearIsometry.integral_comp_comm (𝕜 := ℝ) (InnerProductSpace.toDualMap ℝ V) _)
  congr with y z
  change _ = ⟪_, z⟫_ℝ
  simp [inner_smul_left]
  ring

private theorem inner_integral_smul (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) (μ : V) :
    ⟪∫ ξ, F ξ • ξ ∂gaussianMeasure V 1, μ⟫_ℝ = ∫ ξ, F ξ * ⟪ξ, μ⟫_ℝ ∂gaussianMeasure V 1 := by
  rw [real_inner_comm, ← integral_inner (integrable_smul hF hb)]
  simp only [real_inner_smul_right, real_inner_comm μ]

/-- For a unit vector `μ`, `|⟪∇F_1(0), μ⟫| ≤ 2π b ∫ |⟪ξ, μ⟫| dν_1 = 2 b`. -/
private theorem abs_inner_grad1_le (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) {μ : V} (hμ : ‖μ‖ = 1) :
    |⟪grad1 F, μ⟫_ℝ| ≤ 2 * b := by
  have moment : ∫ ξ, |⟪μ, ξ⟫_ℝ| ∂gaussianMeasure V 1 = 1 / π := by
    rw [← integral_map (f := fun u : ℝ => |u|) (by fun_prop) (by fun_prop), gaussianMeasure_map_inner, hμ, mul_one,
      integral_abs_realGaussian one_pos]
  have pointwise (ξ) : ‖F ξ * ⟪ξ, μ⟫_ℝ‖ ≤ b * |⟪μ, ξ⟫_ℝ| := by
    rw [norm_mul, real_inner_comm]
    exact mul_le_mul_of_nonneg_right (hb ξ) (abs_nonneg _)
  have int : Integrable (fun ξ => b * |⟪μ, ξ⟫_ℝ|) (gaussianMeasure V 1) :=
    (integrable_id.const_inner (𝕜 := ℝ) μ).abs.const_mul b
  calc |⟪grad1 F, μ⟫_ℝ| = 2 * π * ‖∫ ξ, F ξ * ⟪ξ, μ⟫_ℝ ∂gaussianMeasure V 1‖ := by
        rw [grad1_eq hF hb, real_inner_smul_left, inner_integral_smul hF hb, abs_mul, abs_of_pos two_pi_pos,
          norm_eq_abs]
    _ ≤ 2 * π * ∫ ξ, b * |⟪μ, ξ⟫_ℝ| ∂gaussianMeasure V 1 := by
        gcongr
        exact norm_integral_le_of_norm_le int (.of_forall pointwise)
    _ = 2 * b := by
        rw [integral_const_mul, moment]
        field_simp

/-- PAPER. P03 Lemma 7.1; the first clause says that the gradient exists. -/
theorem grad1_spec (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) : DifferentiableAt ℝ (smooth 1 F) 0 ∧
    grad1 F = (2 * π) • ∫ ξ, F ξ • ξ ∂gaussianMeasure V 1 ∧ ‖grad1 F‖ ≤ 2 * b := by
  have b_nonneg : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  refine ⟨(contDiff_smooth hF hb one_pos).differentiable (by simp) 0, grad1_eq hF hb, ?_⟩
  exact P02.norm_le_of_inner (by positivity) fun _ unit => le_of_abs_le (abs_inner_grad1_le hF hb unit)

/-- The formula of Lemma 7.1, paired with a vector. -/
theorem inner_grad1 (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) (μ : V) :
    ⟪grad1 F, μ⟫_ℝ = 2 * π * ∫ ξ, F ξ * ⟪ξ, μ⟫_ℝ ∂gaussianMeasure V 1 := by
  obtain ⟨-, formula, -⟩ := grad1_spec hF hb
  rw [formula, real_inner_smul_left, inner_integral_smul hF hb]

/-- `∇F_1` is bounded, by Lemma 7.1 for the translates of `F`. -/
theorem norm_fderiv_smooth_le (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) (x : V) :
    ‖fderiv ℝ (smooth 1 F) x‖ ≤ 2 * b := by
  have le : ‖grad1 fun y => F (x + y)‖ ≤ 2 * b := (grad1_spec (by fun_prop) fun y => hb _).2.2
  have shift : smooth 1 (fun y => F (x + y)) = fun y => smooth 1 F (x + y) := by
    ext y
    simp only [smooth, add_assoc]
  rwa [grad1, gradient, LinearIsometryEquiv.norm_map, shift, fderiv_comp_add_left, add_zero] at le

/-! ## The weight `w` -/

/-- PAPER. P03 Definition 7.2, the text after it: `w` is odd. -/
theorem wt_neg (s : ℝ) : wt (-s) = -wt s := by
  simp [wt, sign_neg]

theorem measurable_sign : Measurable sign :=
  .ite measurableSet_Iio measurable_const (.ite measurableSet_Ioi measurable_const measurable_const)

theorem measurable_wt : Measurable wt := by
  refine measurable_sign.mul (Measurable.comp (g := fun s => (gaussianMeasure ℝ 1).real (Set.Ioi s)) ?_
    continuous_abs.measurable)
  exact Antitone.measurable fun s t h => measureReal_mono (Set.Ioi_subset_Ioi h)

/-- `±1` if `s` lies between `0` and `x`, with the orientation of the interval as sign. -/
private noncomputable def btw (x s : ℝ) : ℝ := (Set.Ioo 0 x).indicator 1 s - (Set.Ioo x 0).indicator 1 s

private theorem measurable_btw : Measurable (Function.uncurry btw) := by
  unfold btw Set.indicator
  exact .sub (.ite (by measurability) measurable_const measurable_const)
    (.ite (by measurability) measurable_const measurable_const)

/-- A point `s > 0` lies between `0` and `x` with probability `w(s)`; a point `s < 0` with probability `-w(s)`, and the
orientation contributes the factor `-1`. -/
private theorem integral_btw (s : ℝ) : ∫ x, btw x s ∂gaussianMeasure ℝ 1 = wt s := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · have below (x) : btw x s = -(Set.Iio s).indicator 1 x := by simp [btw, Set.indicator_apply, h, h.not_gt]
    simp only [below]
    rw [integral_neg, integral_indicator_one measurableSet_Iio, wt, sign_of_neg h, abs_of_neg h,
      ← Measure.map_neg_eq_self (gaussianMeasure ℝ 1), map_measureReal_apply (by fun_prop) measurableSet_Iio,
      Measure.map_neg_eq_self]
    simp
  · simp [btw, wt]
  · have above (x) : btw x s = (Set.Ioi s).indicator 1 x := by simp [btw, Set.indicator_apply, h, h.not_gt]
    simp only [above]
    rw [integral_indicator_one measurableSet_Ioi, wt, sign_of_pos h, abs_of_pos h, one_mul]

private theorem integrable_btw (x : ℝ) : Integrable (btw x) :=
  ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp))).sub
    ((integrable_indicator_iff measurableSet_Ioo).2 (integrableOn_const (by simp)))

private theorem integral_mul_btw (g : ℝ → ℝ) (x : ℝ) : ∫ s, g s * btw x s = ∫ s in (0)..x, g s := by
  rcases le_total 0 x with h | h
  · rw [intervalIntegral.integral_of_le h, integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo]
    simp [btw, Set.Ioo_eq_empty_of_le h, Set.indicator_apply]
  · rw [intervalIntegral.integral_of_ge h, integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo,
      ← integral_neg]
    simp [btw, Set.Ioo_eq_empty_of_le h, Set.indicator_apply]

private theorem integral_sign (x : ℝ) : ∫ s in (0)..x, s.sign = |x| := by
  rcases le_total 0 x with h | h
  · rw [intervalIntegral.integral_of_le h, setIntegral_congr_fun measurableSet_Ioc fun s hs => sign_of_pos hs.1]
    simp [h, abs_of_nonneg]
  · rw [intervalIntegral.integral_of_ge h, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun s hs => sign_of_neg hs.2]
    simp [h, abs_of_nonpos]

private theorem integrable_btw_prod : Integrable (Function.uncurry btw) ((gaussianMeasure ℝ 1).prod volume) := by
  refine (integrable_prod_iff measurable_btw.aestronglyMeasurable).2 ⟨.of_forall integrable_btw, ?_⟩
  have e (x s : ℝ) : ‖btw x s‖ = s.sign * btw x s := by
    rcases lt_trichotomy s 0 with h | rfl | h
    · simp [btw, Set.indicator_apply, h, h.not_gt, sign_of_neg, apply_ite abs]
      split_ifs <;> simp
    · simp [btw]
    · simp [btw, Set.indicator_apply, h, h.not_gt, sign_of_pos, apply_ite abs]
  simp only [Function.uncurry, e, integral_mul_btw, integral_sign]
  exact integrable_id.abs

/-- The exchange of the two integrals. -/
private theorem integral_mul_wt {g : ℝ → ℝ} (hg : Measurable g) (hb : ∀ s, |g s| ≤ b) :
    ∫ x, (∫ s in (0)..x, g s) ∂gaussianMeasure ℝ 1 = ∫ s, g s * wt s := by
  simp only [← integral_mul_btw, ← integral_btw, ← integral_const_mul]
  exact integral_integral_swap (integrable_btw_prod.bdd_mul (hg.comp measurable_snd).aestronglyMeasurable
    (.of_forall fun p => hb p.2))

theorem integrable_wt : Integrable wt := by
  simpa [integral_btw, -gaussianMeasure_real] using integrable_btw_prod.integral_prod_right

/-- PAPER. P03 Definition 7.2, the text after it: `∫ |w| ds = ∫ |x| dν_1(x) = 1/π`, by Fubini's theorem. -/
theorem integral_abs_wt : ∫ s, |wt s| = ∫ x, |x| ∂gaussianMeasure ℝ 1 ∧ ∫ s, |wt s| = 1 / π := by
  have hs (s : ℝ) : |s.sign| ≤ 1 := by rcases sign_apply_eq s with h | h | h <;> simp [h]
  have e (s : ℝ) : |wt s| = s.sign * wt s := by
    rcases sign_apply_eq s with h | h | h <;> simp [wt, h]
  have fubini : ∫ s, |wt s| = ∫ x, |x| ∂gaussianMeasure ℝ 1 := by
    simp only [e, ← integral_mul_wt measurable_sign hs, integral_sign]
  exact ⟨fubini, by rw [fubini, gaussianMeasure_real, integral_abs_realGaussian one_pos]⟩

/-! ## The function `f^ζ` -/

/-- PAPER. P03 Definition 7.2, the text after it: `f^ζ` is a Borel function. -/
theorem measurable_tilt (hf : IsAcceptanceFunction f) (ζ : V) : Measurable (tilt f ζ) := by
  have hm : Measurable fun p : V × ℝ => f (p.1 + p.2 • ζ) * wt p.2 :=
    (hf.measurable.comp (by fun_prop)).mul (measurable_wt.comp measurable_snd)
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

section
omit [FiniteDimensional ℝ V]

private theorem integrable_mul_wt (hf : IsAcceptanceFunction f) (ζ x : V) : Integrable fun s => f (x + s • ζ) * wt s :=
  integrable_wt.bdd_mul (hf.measurable.comp (by fun_prop)).aestronglyMeasurable (.of_forall fun s => hf.abs_le _)

/-- PAPER. P03 Definition 7.2, the text after it: `f^ζ = ∫ (f(· + s ζ) - 1/2) w(s) ds`. -/
theorem tilt_eq_centered (hf : IsAcceptanceFunction f) (ζ x : V) : tilt f ζ x = ∫ s,
    (f (x + s • ζ) - 1 / 2) * wt s := by
  simp only [sub_mul]
  rw [integral_sub (integrable_mul_wt hf ζ x) (integrable_wt.const_mul _), integral_const_mul, integral_odd wt_neg,
    mul_zero, sub_zero, tilt]

/-- PAPER. P03 Section 5.2: the value of `f^ζ` at `x` is a weighted integral of central differences. -/
theorem tilt_eq_differences (hf : IsAcceptanceFunction f) (ζ x : V) :
    tilt f ζ x = ∫ s in Set.Ioi 0, (f (x + s • ζ) - f (x - s • ζ)) * wt s := by
  have plus := integrable_mul_wt hf ζ x
  have minus : Integrable fun s => f (x - s • ζ) * wt s := by
    simpa [sub_eq_add_neg] using integrable_mul_wt hf (-ζ) x
  have left : ∫ s in Set.Iic 0, f (x + s • ζ) * wt s = -∫ s in Set.Ioi 0, f (x - s • ζ) * wt s := by
    rw [← neg_zero, ← integral_comp_neg_Ioi, neg_zero, ← integral_neg]
    simp [wt_neg, sub_eq_add_neg]
  simp only [sub_mul]
  rw [tilt, ← intervalIntegral.integral_Iic_add_Ioi plus.integrableOn plus.integrableOn, left,
    integral_sub plus.integrableOn minus.integrableOn, neg_add_eq_sub]

/-- PAPER. P03 Definition 7.2, the text after it: `|f^ζ| ≤ 1/2π`. -/
theorem abs_tilt_le (hf : IsAcceptanceFunction f) (ζ x : V) : |tilt f ζ x| ≤ 1 / (2 * π) := by
  have pointwise (s : ℝ) : ‖(f (x + s • ζ) - 1 / 2) * wt s‖ ≤ 1 / 2 * |wt s| := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf.abs_sub_half_le _) (abs_nonneg _)
  calc |tilt f ζ x| ≤ ∫ s, 1 / 2 * |wt s| :=
        tilt_eq_centered hf ζ x ▸ norm_integral_le_of_norm_le (integrable_wt.abs.const_mul _) (.of_forall pointwise)
    _ = 1 / (2 * π) := by rw [integral_const_mul, integral_abs_wt.2, one_div_mul_one_div]

end

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
/-- PAPER. P03 Definition 7.2, the text after it: `f^ζ` is `Λ`-periodic if `f` is. -/
theorem periodic_tilt {Λ : Submodule ℤ V} (h : Periodic Λ f) (ζ : V) : Periodic Λ (tilt f ζ) := by
  intro y hy x
  simp only [tilt, add_right_comm x y, h y hy]

/-- PAPER. P03 Definition 7.2, the text after it: `‖g_f(ζ)‖ ≤ 1/π`, by Lemma 7.1. -/
theorem norm_grd_le (hf : IsAcceptanceFunction f) (ζ : V) : ‖grd f ζ‖ ≤ 1 / π := by
  refine (grad1_spec (measurable_tilt hf ζ) (abs_tilt_le hf ζ)).2.2.trans_eq ?_
  field_simp

/-! ## Rank-one updates of the covariance -/

/-- The difference of the means is `∫ φ'(s) w(s) ds` for `φ(s) = f_1(s ζ)`. -/
private theorem integral_normal_sub (hf : IsAcceptanceFunction f) (ζ : V) :
    ∫ x, f x ∂normal (1 + InnerProductSpace.rankOne ℝ ζ ζ) - ∫ x, f x ∂gaussianMeasure V 1 =
      ∫ s, fderiv ℝ (smooth 1 f) (s • ζ) ζ * wt s := by
  have smoothness : ContDiff ℝ (⊤ : ℕ∞) (smooth 1 f) := contDiff_smooth hf.measurable hf.abs_le one_pos
  let φ (s : ℝ) := smooth 1 f (s • ζ)
  let φ' (s : ℝ) := fderiv ℝ (smooth 1 f) (s • ζ) ζ
  have deriv (s) : HasDerivAt φ (φ' s) s :=
    (smoothness.differentiable (by simp) (s • ζ)).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => s • ζ) s
      (by simpa using (hasDerivAt_id s).smul_const ζ)
  have cont : Continuous φ' := ((smoothness.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const
  have bound (s) : |φ' s| ≤ 2 * 1 * ‖ζ‖ := by
    grw [← norm_fderiv_smooth_le hf.measurable hf.abs_le (s • ζ)]
    exact (fderiv ℝ (smooth 1 f) (s • ζ)).le_opNorm ζ
  have int : Integrable φ (gaussianMeasure ℝ 1) :=
    .of_bound (smoothness.continuous.comp (by fun_prop)).aestronglyMeasurable 1
      (.of_forall fun s => abs_smooth_le hf.abs_le one_pos _)
  have wide : ∫ x, f x ∂normal (1 + InnerProductSpace.rankOne ℝ ζ ζ) = ∫ x, φ x ∂gaussianMeasure ℝ 1 := by
    rw [← map_add_smul_cgauss, integral_map (by fun_prop) hf.measurable.aestronglyMeasurable,
      integral_prod_symm _ (hf.comp (by fun_prop)).integrable]
    simp only [φ, smooth, sqrt_one, add_comm]
  have narrow : ∫ x, f x ∂gaussianMeasure V 1 = φ 0 := by simp [φ, smooth]
  rw [wide, narrow, ← integral_mul_wt cont.measurable bound]
  simp only [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => deriv s) (cont.intervalIntegrable _ _)]
  rw [integral_sub int (integrable_const _)]
  simp

/-- `(f^ζ * ν_1)(y) = ∫ f_1(y + s ζ) w(s) ds`, by Fubini's theorem. -/
private theorem smooth_tilt (hf : IsAcceptanceFunction f) (ζ : V) :
    smooth 1 (tilt f ζ) = fun y => ∫ s, smooth 1 f (y + s • ζ) * wt s := by
  ext y
  have hm : Measurable fun p : V × ℝ => f (y + p.1 + p.2 • ζ) * wt p.2 :=
    (hf.measurable.comp (by fun_prop)).mul (measurable_wt.comp measurable_snd)
  have bound (p : V × ℝ) : ‖f (y + p.1 + p.2 • ζ) * wt p.2‖ ≤ 1 * |wt p.2| := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf.abs_le _) (abs_nonneg _)
  simp only [smooth, tilt, ← integral_mul_const, sqrt_one, add_right_comm y (_ • ζ)]
  exact integral_integral_swap
    (((integrable_const (1 : ℝ)).mul_prod integrable_wt.abs).mono' hm.aestronglyMeasurable (.of_forall bound))

/-- PAPER. P03 Theorem 7.3; `normal (2π S)` is `𝒩_S`, and `rankOne ℝ ζ ζ` is `ζ ⊗ ζ`. -/
theorem inner_grd (hf : IsAcceptanceFunction f) (ζ : V) :
    ⟪grd f ζ, ζ⟫_ℝ = ∫ x, f x ∂normal (1 + InnerProductSpace.rankOne ℝ ζ ζ) - ∫ x, f x ∂gaussianMeasure V 1 := by
  have smoothness : ContDiff ℝ (⊤ : ℕ∞) (smooth 1 f) := contDiff_smooth hf.measurable hf.abs_le one_pos
  have int : Integrable fun s => |wt s| * (2 * 1) := integrable_wt.abs.mul_const _
  have bound (y s) : ‖wt s • fderiv ℝ (smooth 1 f) (y + s • ζ)‖ ≤ |wt s| * (2 * 1) := by
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_smooth_le hf.measurable hf.abs_le _) (abs_nonneg _)
  have value (y) : Measurable fun s : ℝ => smooth 1 f (y + s • ζ) :=
    (smoothness.continuous.comp (by fun_prop)).measurable
  have meas : AEStronglyMeasurable (fun s => wt s • fderiv ℝ (smooth 1 f) (0 + s • ζ)) volume :=
    measurable_wt.aestronglyMeasurable.smul
      ((smoothness.continuous_fderiv (by simp)).comp (by fun_prop)).aestronglyMeasurable
  have start : Integrable fun s => smooth 1 f (0 + s • ζ) * wt s :=
    integrable_wt.bdd_mul (value 0).aestronglyMeasurable (.of_forall fun s => abs_smooth_le hf.abs_le one_pos _)
  have deriv (s : ℝ) (y) : HasFDerivAt (fun y => smooth 1 f (y + s • ζ) * wt s)
      (wt s • fderiv ℝ (smooth 1 f) (y + s • ζ)) y :=
    ((hasFDerivAt_comp_add_right _).2 (smoothness.differentiable (by simp) _).hasFDerivAt).mul_const _
  have under : HasFDerivAt (fun y => ∫ s, smooth 1 f (y + s • ζ) * wt s)
      (∫ s, wt s • fderiv ℝ (smooth 1 f) (0 + s • ζ)) 0 :=
    hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
      (.of_forall fun y => ((value y).mul measurable_wt).aestronglyMeasurable) start meas
      (.of_forall fun s y _ => bound y s) int (.of_forall fun s y _ => deriv s y)
  rw [integral_normal_sub hf, grd, grad1, inner_gradient_left, smooth_tilt hf, under.fderiv,
    ContinuousLinearMap.integral_apply (int.mono' meas (.of_forall (bound 0)))]
  simp [mul_comm]

end

/-! ## Systems of gradients -/

open Matrix

variable {m : ℕ} {θ : ℝ} {ι : Type} [Fintype ι]

private theorem repr_dotProduct (b : OrthonormalBasis ι ℝ V) (x y : V) : b.repr x ⬝ᵥ b.repr y = ⟪x, y⟫_ℝ := by
  rw [← b.repr.inner_map_map, EuclideanSpace.inner_eq_dot]

/-- The first assertion of Lemma 8.6 in an orthonormal basis; `A` is the matrix of `Ĝ* Ĝ`. -/
private theorem two_mul_det_lt [DecidableEq ι] (hθ : 0 < θ) (b : OrthonormalBasis ι ℝ V) {A : Matrix ι ι ℝ}
    (hA : A.PosSemidef) {ζ g : V} (h1 : ‖ζ‖ ^ 2 ≤ 1 / 2) (small : quad A (b.repr ζ) < θ ^ 2 * ‖ζ‖ ^ 2)
    (large : θ ≤ |⟪g, ζ⟫_ℝ|) :
    2 * (A + θ ^ 2 • 1).det < (A + θ ^ 2 • 1 + vecMulVec (b.repr g) (b.repr g)).det := by
  set S := A + θ ^ 2 • 1 with hS
  have posDef : S.PosDef := .posSemidef_add hA (PosDef.one.smul (pow_pos hθ 2))
  have nonzero : (b.repr g).ofLp ≠ 0 := fun zero => by simp [← repr_dotProduct b, zero, hθ.not_ge] at large
  have pos : 0 < quad S⁻¹ (b.repr g) := posDef.inv.quad_pos nonzero
  have form : quad S (b.repr ζ) < 2 * θ ^ 2 * ‖ζ‖ ^ 2 := by
    rw [hS, map_add, Pi.add_apply, map_smul, Pi.smul_apply, smul_eq_mul, quad_one, repr_dotProduct,
      real_inner_self_eq_norm_sq]
    linarith
  have chain : θ ^ 2 < θ ^ 2 * quad S⁻¹ (b.repr g) :=
    calc θ ^ 2 ≤ ⟪g, ζ⟫_ℝ ^ 2 := by simpa using pow_le_pow_left₀ hθ.le large 2
      _ ≤ quad S⁻¹ (b.repr g) * quad S (b.repr ζ) := repr_dotProduct b g ζ ▸ dotProduct_sq_le posDef _ _
      _ < quad S⁻¹ (b.repr g) * (2 * θ ^ 2 * ‖ζ‖ ^ 2) := by gcongr
      _ ≤ quad S⁻¹ (b.repr g) * (2 * θ ^ 2 * (1 / 2)) := by gcongr
      _ = _ := by ring
  have one_lt : 1 < quad S⁻¹ (b.repr g) := (lt_mul_iff_one_lt_right (pow_pos hθ 2)).1 chain
  have determinant : (S + vecMulVec (b.repr g) (b.repr g)).det = (1 + quad S⁻¹ (b.repr g)) * S.det := by
    simpa [mul_comm] using det_add_smul_vecMulVec posDef.isUnit_det 1 (b.repr g)
  rw [determinant]
  gcongr
  linarith

/-- At `x₀ = 2 lg K` we have `2^x₀ = K² ≥ 1 + x₀ K`, and the derivative of `2^x` exceeds `K` from there on. -/
private theorem lt_of_two_rpow_lt {x K : ℝ} (hK : 16 ≤ K) (h : 2 ^ x < 1 + x * K) : x < 2 * logb 2 K := by
  by_contra! hx
  set x₀ := 2 * logb 2 K with hx₀
  have value : (2 : ℝ) ^ x₀ = K ^ 2 := by logs [hx₀]
  have start : 1 + x₀ * K ≤ K ^ 2 := by
    have : x₀ ≤ K - 1 := by logs [hx₀]
    nlinarith
  have derivative (y : ℝ) : HasDerivAt (2 ^ · : ℝ → ℝ) (2 ^ y * log 2) y :=
    (hasStrictDerivAt_const_rpow two_pos y).hasDerivAt
  have slope (y : ℝ) (hy : x₀ ≤ y) : K < 2 ^ y * log 2 :=
    calc K < K ^ 2 * log 2 := by nlinarith [log_two_gt_d9]
      _ ≤ 2 ^ y * log 2 := by
        rw [← value]
        gcongr
        exact one_le_two
  have increase : K * (x - x₀) ≤ 2 ^ x - 2 ^ x₀ :=
    (convex_Ici x₀).mul_sub_le_image_sub_of_le_deriv (fun y _ => (derivative y).continuousAt.continuousWithinAt)
      (fun y _ => (derivative y).differentiableAt.differentiableWithinAt)
      (fun y hy => (derivative y).deriv ▸ (slope y (interior_subset hy)).le) x₀ Set.self_mem_Ici x hx hx
  linarith

variable [FiniteDimensional ℝ V]

/-- The matrix of `Ĝ* Ĝ + θ² Id` and of its update by `ĝ ⊗ ĝ` in an orthonormal basis. -/
private theorem det_eq [DecidableEq ι] (b : OrthonormalBasis ι ℝ V) (G : V →ₗ[ℝ] Vec (Fin m)) (g : V) :
    LinearMap.det (G.adjoint ∘ₗ G + θ ^ 2 • LinearMap.id) =
        ((G.adjoint ∘ₗ G).toMatrix b.toBasis b.toBasis + θ ^ 2 • 1).det ∧
      LinearMap.det (G.adjoint ∘ₗ G + (InnerProductSpace.rankOne ℝ g g).toLinearMap + θ ^ 2 • LinearMap.id) =
        ((G.adjoint ∘ₗ G).toMatrix b.toBasis b.toBasis + θ ^ 2 • 1 + vecMulVec (b.repr g) (b.repr g)).det := by
  have rank_one : (InnerProductSpace.rankOne ℝ g g).toLinearMap.toMatrix b.toBasis b.toBasis =
      vecMulVec (b.repr g) (b.repr g) := by
    ext
    simp [LinearMap.toMatrix_apply, vecMulVec_apply, b.repr_apply_apply, real_inner_comm, mul_comm]
  simp only [← LinearMap.det_toMatrix b.toBasis, map_add, map_smul, LinearMap.toMatrix_id, rank_one, add_right_comm,
    and_self]

/-- PAPER. P03 Lemma 8.6, first assertion; `rankOne ℝ g g` is `g ⊗ g`. -/
theorem growth (hθ : 0 < θ) (G : V →ₗ[ℝ] Vec (Fin m)) {ζ g : V} (_h0 : 0 < ‖ζ‖ ^ 2) (h1 : ‖ζ‖ ^ 2 ≤ 1 / 2)
    (hG : ‖G ζ‖ < θ * ‖ζ‖) (hg : θ ≤ |⟪g, ζ⟫_ℝ|) :
    2 * LinearMap.det (G.adjoint ∘ₗ G + θ ^ 2 • LinearMap.id) <
      LinearMap.det (G.adjoint ∘ₗ G + (InnerProductSpace.rankOne ℝ g g).toLinearMap + θ ^ 2 • LinearMap.id) := by
  let b := stdOrthonormalBasis ℝ V
  have form : quad ((G.adjoint ∘ₗ G).toMatrix b.toBasis b.toBasis) (b.repr ζ) = ‖G ζ‖ ^ 2 := by
    have image : (G.adjoint ∘ₗ G).toMatrix b.toBasis b.toBasis *ᵥ b.repr ζ = b.repr (G.adjoint (G ζ)) :=
      (G.adjoint ∘ₗ G).toMatrix_mulVec_repr ..
    rw [quad_apply, image, repr_dotProduct, LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  have sq : ‖G ζ‖ ^ 2 < θ ^ 2 * ‖ζ‖ ^ 2 := mul_pow θ _ 2 ▸ pow_lt_pow_left₀ hG (norm_nonneg _) two_ne_zero
  rw [(det_eq b G g).1, (det_eq b G g).2]
  exact two_mul_det_lt hθ b ((LinearMap.posSemidef_toMatrix_iff b).2 G.isPositive_adjoint_comp_self) h1 (form ▸ sq) hg

/-- The first assertion for the map with the rows `ĝ_j`, `j < i`: the step of the induction. -/
private theorem growth_rows [DecidableEq ι] (hθ : 0 < θ) (b : OrthonormalBasis ι ℝ V) {g : Fin m → V} {i : Fin m}
    {ζ : V} (h0 : 0 < ‖ζ‖ ^ 2) (h1 : ‖ζ‖ ^ 2 ≤ 1 / 2)
    (small : ∑ j ∈ Finset.Iio i, ⟪g j, ζ⟫_ℝ ^ 2 < θ ^ 2 * ‖ζ‖ ^ 2)
    (large : θ ≤ |⟪g i, ζ⟫_ℝ|) : 2 * (regularizedGram (θ ^ 2) 1 (fun j => b.repr (g j)) (.Iio i)).det <
      (regularizedGram (θ ^ 2) 1 (fun j => b.repr (g j)) (.Iic i)).det := by
  let G : V →ₗ[ℝ] Vec (Fin m) := rowMap fun j => if j < i then g j else 0
  have apply (x j) : G x j = if j < i then ⟪g j, x⟫_ℝ else 0 := by simp [G, apply_ite (⟪·, x⟫_ℝ)]
  have inner_eq (x y) : ⟪G x, G y⟫_ℝ = ∑ j ∈ Finset.Iio i, ⟪g j, x⟫_ℝ * ⟪g j, y⟫_ℝ := by
    rw [PiLp.inner_apply, ← Finset.sum_subset (Finset.Iio i).subset_univ fun j _ hj => by simp_all]
    exact Finset.sum_congr rfl fun j hj => by simp_all [mul_comm]
  have matrix : (G.adjoint ∘ₗ G).toMatrix b.toBasis b.toBasis =
      ∑ j ∈ Finset.Iio i, vecMulVec (b.repr (g j)) (b.repr (g j)) := by
    ext
    simp [LinearMap.toMatrix_apply, b.repr_apply_apply, LinearMap.adjoint_inner_right, inner_eq, Matrix.sum_apply,
      vecMulVec_apply, real_inner_comm]
  have short : ‖G ζ‖ < θ * ‖ζ‖ := by
    refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
    simpa only [← real_inner_self_eq_norm_sq (G ζ), inner_eq, mul_pow, ← sq] using small
  have doubles := growth hθ G h0 h1 short large
  rw [(det_eq b G (g i)).1, (det_eq b G (g i)).2, matrix] at doubles
  simpa only [regularizedGram, one_smul, ← Finset.Iio_insert, Finset.sum_insert Finset.notMem_Iio_self, add_comm,
    add_left_comm, add_assoc] using doubles

/-- PAPER. P03 Lemma 8.6, second assertion. -/
theorem growth_count (hk : 1 ≤ finrank ℝ V) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 8) {g : Fin m → V} (hg : ∀ i, ‖g i‖ ≤ 1 / 2)
    (h : ∀ i, ∃ ζ : V, 0 < ‖ζ‖ ^ 2 ∧ ‖ζ‖ ^ 2 ≤ 1 / 2 ∧ ∑ j ∈ Finset.Iio i, ⟪g j, ζ⟫_ℝ ^ 2 < θ ^ 2 * ‖ζ‖ ^ 2 ∧
      θ ≤ |⟪g i, ζ⟫_ℝ|) :
    (m : ℝ) < 4 * finrank ℝ V * logb 2 (1 / (2 * θ)) := by
  set k := finrank ℝ V
  have k_pos : (0 : ℝ) < k := mod_cast hk
  obtain rfl | hm := m.eq_zero_or_pos
  · logs
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let b := stdOrthonormalBasis ℝ V
  let S := regularizedGram (θ ^ 2) 1 fun j => (b.repr (g j)).ofLp
  have short (i) : b.repr (g i) ⬝ᵥ b.repr (g i) ≤ 1 / 4 := by
    grw [repr_dotProduct, real_inner_self_eq_norm_sq, hg]
    norm_num
  have doubles (i) : 2 * (S (.Iio i)).det < (S (.Iic i)).det :=
    have ⟨_, h0, h1, small, large⟩ := h i
    growth_rows hθ b h0 h1 small large
  have exceeds : 2 ^ m * (θ ^ 2) ^ k < (S .univ).det := by
    simpa using two_pow_mul_lt_det hm doubles
  have means : (S .univ).det ≤ (θ ^ 2 + m / (4 * k)) ^ k :=
    (det_regularizedGram_le (pow_pos hθ 2).le zero_le_one short).trans_eq (by rw [Fintype.card_fin]; ring)
  set K := 1 / (4 * θ ^ 2) with hK
  have power : (2 : ℝ) ^ (m / k : ℝ) < 1 + m / k * K := by
    refine lt_of_mul_lt_mul_right (lt_of_pow_lt_pow_left₀ k (by positivity) ?_) (pow_pos hθ 2).le
    calc (2 ^ (m / k : ℝ) * θ ^ 2) ^ k = 2 ^ m * (θ ^ 2) ^ k := by
          rw [mul_pow, ← rpow_mul_natCast zero_le_two, div_mul_cancel₀ _ k_pos.ne', rpow_natCast]
      _ < (θ ^ 2 + m / (4 * k)) ^ k := exceeds.trans_le means
      _ = _ := by rw [hK]; congr 1; field
  have large : 16 ≤ K := by logs [hK]
  have start : 2 * logb 2 K = 4 * logb 2 (1 / (2 * θ)) := by
    rw [hK]
    logs
  have ratio_lt : (m / k : ℝ) < 4 * logb 2 (1 / (2 * θ)) := start ▸ lt_of_two_rpow_lt large power
  rw [div_lt_iff₀ k_pos] at ratio_lt
  linarith

end QL.P03
