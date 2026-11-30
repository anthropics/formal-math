/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Lemmas.Notions
public import QL.P02.Background.Basic
public import QL.Gauss.Continuous.Normal
import QL.Gauss.Family.Sum

/-! # Paper 3, Section 6: Gaussian measures

The measure `𝒩_Σ` of the paper, with the covariance `Σ`, is `normal (2π Σ)` (`integral_inner_sq_normal`). -/

public section

namespace QL.P03

open MeasureTheory ProbabilityTheory Real Operator InnerProductSpace
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] {s t t' : ℝ}

/-- PAPER. P03 Section 6: `ν_(√t) * ν_(√t') = ν_(√(t + t'))`. -/
theorem cgauss_conv (ht : 0 < t) (ht' : 0 < t') :
    gaussianMeasure V √t ∗ gaussianMeasure V √t' = gaussianMeasure V √(t + t') := by
  rw [gaussianMeasure_conv, sq_sqrt ht.le, sq_sqrt ht'.le]

/-- PAPER. P03 Section 6: the coordinates in an orthonormal basis are independent and normal with mean `0` and variance
`t / 2π`. -/
theorem map_repr_cgauss {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (ht : 0 < t) :
    (gaussianMeasure V √t).map (fun x i => b.repr x i) = Measure.pi fun _ => gaussianReal 0 (t / (2 * π)).toNNReal := by
  rw [gaussianMeasure_map_repr, Common.realGaussian, sq_sqrt ht.le]

/-- PAPER. P03 Section 6: `ν_(√t) = 𝒩_((t / 2π) Id)`. -/
theorem cgauss_eq_normal (ht : 0 < t) : gaussianMeasure V √t = normal (t • 1) := by
  rw [← normal_smul_one, sq_sqrt ht.le]

section
variable {U V W : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [MeasurableSpace U] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [MeasurableSpace V] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [MeasurableSpace W]

/-- Under `μ`, the number `⟨t, x⟩` is a centered Gaussian of squared width `Q t`, for every `t`. -/
@[expose] def Centered (μ : Measure V) (Q : V → ℝ) : Prop := ∀ t, charFun μ t = Real.exp (-(Q t / (4 * π)))

/-- A linear function of two independent vectors; `a` and `b` are the adjoints of its two parts. -/
theorem Centered.map_prod [BorelSpace W] {μ : Measure U} {ν : Measure V} [SFinite μ] [SFinite ν] {P Q}
    (hμ : Centered μ P) (hν : Centered ν Q) {f : U × V → W} (hf : Measurable f) (a : W → U) (b : W → V)
    (adjoint : ∀ t u v, ⟪f (u, v), t⟫_ℝ = ⟪u, a t⟫_ℝ + ⟪v, b t⟫_ℝ) :
    Centered ((μ.prod ν).map f) fun t => P (a t) + Q (b t) := fun t => by
  rw [add_div, neg_add, exp_add, Complex.ofReal_mul, ← hμ, ← hν, charFun_apply,
    integral_map hf.aemeasurable (by fun_prop), charFun_apply, charFun_apply, ← integral_prod_mul]
  exact integral_congr_ae (ae_of_all _ fun ⟨u, v⟩ => by simp [adjoint, add_mul, Complex.exp_add])

variable [FiniteDimensional ℝ V] [BorelSpace V]

theorem Centered.ext {μ ν : Measure V} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {P Q} (hμ : Centered μ P)
    (hν : Centered ν Q) (h : ∀ t, P t = Q t) : μ = ν :=
  Measure.ext_of_charFun (funext fun t => by rw [hμ, hν, h])

theorem centered_gaussianMeasure (s : ℝ) : Centered (gaussianMeasure V s) fun t => s ^ 2 * ‖t‖ ^ 2 :=
  charFun_gaussianMeasure s

theorem centered_normal {T : Op V} (hT : 0 ≤ T) : Centered (normal T) (qf T) := charFun_normal hT

end

/-- The component of `x ∼ ν_1` along `e` is replaced by `t e` with `t ∼ ν_r`. -/
theorem centered_resample {e : V} {r : ℝ} (he : s ^ 2 * ‖e‖ ^ 2 = 1) :
    Centered (((gaussianMeasure V 1).prod (gaussianMeasure ℝ r)).map fun p => p.1 - (s ^ 2 * ⟪e, p.1⟫_ℝ) • e + p.2 • e)
      fun y => ‖y‖ ^ 2 + (r ^ 2 - s ^ 2) * ⟪e, y⟫_ℝ ^ 2 := by
  have adjoint (y x : V) (t : ℝ) : ⟪x - (s ^ 2 * ⟪e, x⟫_ℝ) • e + t • e, y⟫_ℝ =
      ⟪x, y - (s ^ 2 * ⟪e, y⟫_ℝ) • e⟫_ℝ + ⟪t, ⟪e, y⟫_ℝ⟫_ℝ := by
    simp [inner_add_left, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, real_inner_comm e x]
    ring
  convert (centered_gaussianMeasure 1).map_prod (centered_gaussianMeasure r)
    (f := fun p => p.1 - (s ^ 2 * ⟪e, p.1⟫_ℝ) • e + p.2 • e) (by fun_prop) _ _ adjoint using 2 with y
  rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm e y, mul_pow, norm_eq_abs, norm_eq_abs, sq_abs,
    sq_abs]
  linear_combination -s ^ 2 * ⟪e, y⟫_ℝ ^ 2 * he

theorem one_add_smul_rankOne_nonneg {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {c : ℝ} (hc : 0 ≤ c)
    (x : V) : 0 ≤ 1 + c • rankOne ℝ x x :=
  add_nonneg pos_one.nonneg (smul_nonneg hc (rankOne_nonneg x))

/-- PAPER. P03 Theorem 7.3, Lemma 11.3: `Id + ζ ⊗ ζ` is positive semidefinite. -/
theorem one_add_rankOne_nonneg {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : V) :
    0 ≤ 1 + rankOne ℝ x x := by simpa using one_add_smul_rankOne_nonneg zero_le_one x

/-- Proof of Theorem 7.3: if `ξ ∼ ν_1` on `V` and `x ∼ ν_1` on `ℝ` are independent, then
`ξ + x ζ ∼ 𝒩_((Id + ζ ⊗ ζ) / 2π)`. -/
theorem map_add_smul_cgauss (ζ : V) : ((gaussianMeasure V 1).prod (gaussianMeasure ℝ 1)).map (fun p => p.1 + p.2 • ζ) =
    normal (1 + rankOne ℝ ζ ζ) := by
  have adjoint (y x : V) (t : ℝ) : ⟪x + t • ζ, y⟫_ℝ = ⟪x, y⟫_ℝ + ⟪t, ⟪ζ, y⟫_ℝ⟫_ℝ := by
    simp [inner_add_left, inner_smul_left, mul_comm]
  refine ((centered_gaussianMeasure 1).map_prod (centered_gaussianMeasure 1) (by fun_prop) _ _ adjoint).ext
    (centered_normal (one_add_rankOne_nonneg ζ)) fun y => by simp

/-- PAPER. P03 Section 6: the density of the translate of `ν_(√t)` by `y`. -/
theorem map_add_cgauss (ht : 0 < t) (y : V) : (gaussianMeasure V √t).map (y + ·) =
    (gaussianMeasure V √t).withDensity fun x => .ofReal (exp ((2 * π * ⟪x, y⟫_ℝ - π * ‖y‖ ^ 2) / t)) := by
  rw [gaussianMeasure_map_add_eq_tilt (sqrt_pos.2 ht), sq_sqrt ht.le]

/-- PAPER. P03 Section 6: the integral of the square of this density. -/
theorem integral_sq_density (ht : 0 < t) (y : V) :
    Integrable (fun x => exp ((2 * π * ⟪x, y⟫_ℝ - π * ‖y‖ ^ 2) / t) ^ 2) (gaussianMeasure V √t) ∧
      ∫ x, exp ((2 * π * ⟪x, y⟫_ℝ - π * ‖y‖ ^ 2) / t) ^ 2 ∂gaussianMeasure V √t = exp (2 * π * ‖y‖ ^ 2 / t) := by
  have e (x : V) : exp ((2 * π * ⟪x, y⟫_ℝ - π * ‖y‖ ^ 2) / t) ^ 2 =
      exp (-(2 * π * ‖y‖ ^ 2 / t)) * exp (4 * π / t * ⟪y, x⟫_ℝ) := by
    rw [← exp_nat_mul, ← exp_add, real_inner_comm]
    congr 1
    ring
  simp only [e]
  refine ⟨(integrable_exp_inner _ y).const_mul _, ?_⟩
  rw [integral_const_mul, integral_exp_inner_gaussianMeasure, ← exp_add, sq_sqrt ht.le]
  congr 1
  field

variable {F : V → ℝ} {b : ℝ}

theorem abs_smooth_le (hb : ∀ x, |F x| ≤ b) (_ht : 0 < t) (x : V) : |smooth t F x| ≤ b := by
  simpa [smooth] using norm_integral_le_of_norm_le_const (μ := gaussianMeasure V √t) (f := fun z => F (x + z))
    (.of_forall fun z => hb _)

/-- PAPER. P03 Section 6: `F_t` is a smooth function. -/
theorem contDiff_smooth (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) (ht : 0 < t) : ContDiff ℝ (⊤ : ℕ∞) (smooth t F) := by
  rw [show smooth t F = _ from funext (integral_add_gaussianMeasure (sqrt_pos.2 ht) F)]
  refine contDiff_iff_contDiffAt.2 fun x => .const_smul _ ?_
  exact (GaussFamily.width contDiffAt_const contDiffAt_id.neg (sqrt_pos.2 ht).ne').contDiffAt_integral
    gaussFinite_volume (.of_mild (.of_bound hb) hF.aestronglyMeasurable)

/-- `(F_t')_t = F_(t + t')` -/
theorem smooth_smooth (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) (ht : 0 < t) (ht' : 0 < t') :
    smooth t (smooth t' F) = smooth (t + t') F := by
  ext x
  unfold smooth
  rw [← cgauss_conv ht ht', integral_conv (f := fun z => F (x + z))
    (.of_bound (hF.comp (measurable_const_add x)).aestronglyMeasurable b (.of_forall fun z => hb _))]
  simp only [add_assoc]

end QL.P03
