/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Weight.Mild
public import QL.Prob.Measure.Pi
public import QLStatement.Base.Math.Measure
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import QL.Prob.Measure.Determining

/-! # The continuous Gaussian `gaussianMeasure F s` and its linear images; on the line it is `realGaussian s` -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Module Real Common
open scoped InnerProductSpace

attribute [fun_prop] LinearMap.continuous_of_finiteDimensional

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace F']
  [BorelSpace F'] {s s' : ℝ}

/-! ## Characteristic functions and linear images -/

theorem charFun_gaussianMeasure (s : ℝ) (y : F) :
    charFun (gaussianMeasure F s) y = Real.exp (-(s ^ 2 * ‖y‖ ^ 2 / (4 * π))) := by
  rw [gaussianMeasure, charFun_map_smul, charFun_stdGaussian, norm_smul, ← Complex.ofReal_pow, mul_pow, norm_eq_abs,
    sq_abs, div_pow, sq_sqrt (by positivity)]
  push_cast
  ring_nf

theorem charFun_realGaussian (s y : ℝ) : charFun (realGaussian s) y = Real.exp (-(s ^ 2 * y ^ 2 / (4 * π))) := by
  rw [realGaussian, charFun_gaussianReal, coe_toNNReal _ (by positivity)]
  push_cast
  ring_nf

@[simp] theorem gaussianMeasure_real (s : ℝ) : gaussianMeasure ℝ s = realGaussian s :=
  Measure.ext_of_charFun (funext fun y => by rw [charFun_gaussianMeasure, charFun_realGaussian, norm_eq_abs, sq_abs])

omit [BorelSpace F] in
theorem gaussianMeasure_sqrt_two_pi : gaussianMeasure F √(2 * π) = stdGaussian F := by
  rw [gaussianMeasure, div_self (by positivity)]
  simp

theorem gaussianMeasure_congr (h : s ^ 2 = s' ^ 2) : gaussianMeasure F s = gaussianMeasure F s' :=
  Measure.ext_of_charFun (funext fun y => by simp only [charFun_gaussianMeasure, h])

theorem gaussianMeasure_map_smul (a s : ℝ) : (gaussianMeasure F s).map (a • ·) = gaussianMeasure F (a * s) := by
  rw [gaussianMeasure, gaussianMeasure, Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, smul_smul, mul_div_assoc]

/-- The image under a map whose adjoint multiplies norms by `c`. -/
theorem gaussianMeasure_map_of_adjoint (A : F →ₗ[ℝ] F') {c : ℝ} (h : ∀ y, ‖A.adjoint y‖ ^ 2 = c ^ 2 * ‖y‖ ^ 2) (s : ℝ) :
    (gaussianMeasure F s).map A = gaussianMeasure F' (s * c) :=
  Measure.ext_of_charFun (funext fun y => by
    rw [MeasureTheory.charFun_map_linear, charFun_gaussianMeasure, charFun_gaussianMeasure, h, mul_pow, mul_assoc])

theorem gaussianMeasure_map_isometry (e : F ≃ₗᵢ[ℝ] F') (s : ℝ) :
    (gaussianMeasure F s).map e = gaussianMeasure F' s := by
  simpa using gaussianMeasure_map_of_adjoint e.toLinearEquiv.toLinearMap (c := 1)
    (by simp [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]) s

instance : (gaussianMeasure F s).IsNegInvariant := ⟨gaussianMeasure_map_isometry (.neg ℝ) s⟩

/-- A linear form of a sample is a Gaussian variable of width `s ‖v‖`. -/
theorem gaussianMeasure_map_inner (s : ℝ) (v : F) : (gaussianMeasure F s).map (⟪v, ·⟫_ℝ) = realGaussian (s * ‖v‖) := by
  have e : (innerₗ F v).adjoint = .toSpanSingleton ℝ F v :=
    ((LinearMap.eq_adjoint_iff ..).2 fun t y => by simp [real_inner_smul_left, mul_comm]).symm
  simpa using! gaussianMeasure_map_of_adjoint (innerₗ F v) (c := ‖v‖) (by simp [e, norm_smul, mul_pow, mul_comm]) s

theorem gaussianMeasure_eq_pi {ι : Type} [Fintype ι] (s : ℝ) :
    gaussianMeasure (EuclideanSpace ℝ ι) s = (Measure.pi fun _ : ι => realGaussian s).map (WithLp.toLp 2) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  simp only [charFun_pi, charFun_gaussianMeasure, charFun_realGaussian]
  rw [← Complex.ofReal_prod, ← exp_sum, EuclideanSpace.real_norm_sq_eq, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Finset.mul_sum]

/-- A pair of independent Gaussian vectors is a Gaussian vector. -/
theorem measurePreserving_toLp_gaussianMeasure (s : ℝ) : MeasurePreserving (WithLp.toLp 2)
    ((gaussianMeasure F s).prod (gaussianMeasure F' s)) (gaussianMeasure (WithLp 2 (F × F')) s) := by
  refine ⟨by fun_prop, Measure.ext_of_charFun (funext fun t => ?_)⟩
  rw [charFun_prod]
  simp only [charFun_gaussianMeasure, ← Complex.ofReal_mul, ← exp_add, WithLp.prod_norm_sq_eq_of_L2, WithLp.fst,
    WithLp.snd]
  ring_nf

/-- The coordinates in an orthonormal basis are independent. -/
theorem gaussianMeasure_map_repr {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ F) (s : ℝ) :
    (gaussianMeasure F s).map (fun x i => b.repr x i) = .pi fun _ => realGaussian s := by
  rw [show (fun x i => b.repr x i) = WithLp.ofLp ∘ b.repr from rfl, ← Measure.map_map (by fun_prop) (by fun_prop),
    gaussianMeasure_map_isometry, gaussianMeasure_eq_pi, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

theorem gaussianMeasure_conv (s t : ℝ) :
    gaussianMeasure F s ∗ gaussianMeasure F t = gaussianMeasure F √(s ^ 2 + t ^ 2) := by
  refine Measure.ext_of_charFun (funext fun y => ?_)
  simp only [charFun_conv, charFun_gaussianMeasure, ← Complex.ofReal_mul, ← exp_add,
    sq_sqrt (by positivity : 0 ≤ s ^ 2 + t ^ 2)]
  ring_nf

/-! ## The line -/

theorem gaussianReal_eq_gaussianMeasure (v : NNReal) : gaussianReal 0 v = gaussianMeasure ℝ √(2 * π * v) := by
  rw [gaussianMeasure_real, realGaussian, sq_sqrt (by positivity), mul_div_cancel_left₀ _ two_pi_pos.ne', toNNReal_coe]

@[simp] theorem realGaussian_zero : realGaussian 0 = .dirac 0 := by simp [realGaussian]

instance : (realGaussian s).IsNegInvariant := gaussianMeasure_real s ▸ inferInstance

theorem realGaussian_sqrt_two_pi : realGaussian √(2 * π) = gaussianReal 0 1 := by
  rw [realGaussian, sq_sqrt (by positivity), div_self (by positivity), toNNReal_one]

theorem nullSingletonClass_realGaussian (hs : s ≠ 0) : NullSingletonClass (realGaussian s) :=
  nullSingletonClass_gaussianReal (by rw [Ne, toNNReal_eq_zero, not_le]; positivity)

theorem realGaussian_map_const_mul (a s : ℝ) : (realGaussian s).map (a * ·) = realGaussian (a * s) := by
  simpa using gaussianMeasure_map_smul (F := ℝ) a s

theorem realGaussian_conv (s t : ℝ) : realGaussian s ∗ realGaussian t = realGaussian √(s ^ 2 + t ^ 2) := by
  simpa using gaussianMeasure_conv (F := ℝ) s t

/-- A linear form of independent Gaussians. -/
theorem realGaussian_pi_map_sum {ι : Type} [Fintype ι] (s v : ι → ℝ) :
    (Measure.pi fun i => realGaussian (s i)).map (fun e => ∑ i, v i * e i) = realGaussian √(∑ i, (v i * s i) ^ 2) := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have e : charFun ((Measure.pi fun i => realGaussian (s i)).map fun e => ∑ i, v i * e i) t =
      charFun ((Measure.pi fun i => realGaussian (s i)).map (WithLp.toLp 2)) (WithLp.toLp 2 fun i => t * v i) := by
    rw [charFun_apply_real, charFun_apply, integral_map (Measurable.aemeasurable (by fun_prop)) (by fun_prop),
      integral_map (by fun_prop) (by fun_prop)]
    simp [PiLp.inner_apply, Finset.mul_sum, mul_assoc]
  simp only [e, charFun_pi, charFun_realGaussian, ← Complex.ofReal_prod, ← exp_sum]
  rw [sq_sqrt (by positivity), Finset.sum_neg_distrib, Finset.sum_mul, Finset.sum_div]
  congr! 5
  ring

end QL
