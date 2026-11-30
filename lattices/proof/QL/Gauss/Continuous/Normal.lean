/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Moments
public import QL.Gauss.Weight.Operator
import QL.Prob.Distance.Measure
import QL.Prob.Measure.Density
import QL.Analysis.Operator.DetTrace
public import QL.Analysis.Operator.Definite
public import PaperDetails.Common.Mixtures

/-! # Gaussians whose squared width is a positive operator

`normal T` is centered with covariance `T / (2π)`; for invertible `T` its density is `rhoOp T x / √(det T)`. -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Module Real Operator
open scoped InnerProductSpace

variable {F F' : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F'] [FiniteDimensional ℝ F'] [MeasurableSpace F']
  [BorelSpace F'] {T T' : Op F}

instance (T : Op F) : IsGaussian (normal T) := isGaussian_map _

/-- GUARD. Reading of `normal T`: its characteristic function. -/
theorem charFun_normal (hT : 0 ≤ T) (y : F) : charFun (normal T) y = Real.exp (-(qf T y / (4 * π))) := by
  refine (MeasureTheory.charFun_map_linear _ (CFC.sqrt T).toLinearMap y).trans ?_
  rw [(sqrt_symm T).adjoint_eq, charFun_gaussianMeasure, qf_eq_norm_sqrt hT, one_pow, one_mul]
  rfl

/-- A finite measure is `normal T` as soon as it has the characteristic function. -/
theorem eq_normal {μ : Measure F} [IsFiniteMeasure μ] (hT : 0 ≤ T)
    (h : ∀ y, charFun μ y = Real.exp (-(qf T y / (4 * π)))) : μ = normal T :=
  Measure.ext_of_charFun (funext fun y => (h y).trans (charFun_normal hT y).symm)

theorem normal_smul_one (s : ℝ) : normal (s ^ 2 • (1 : Op F)) = gaussianMeasure F s :=
  (eq_normal (smul_nonneg (sq_nonneg s) pos_one.nonneg) fun y => by simp [charFun_gaussianMeasure]).symm

@[simp] theorem normal_one : normal (1 : Op F) = gaussianMeasure F 1 := by
  simpa using normal_smul_one (F := F) 1

theorem normal_map (hT : 0 ≤ T) (A : F →L[ℝ] F') : (normal T).map A = normal (A ∘L T ∘L A.adjoint) :=
  conj_adjoint A T ▸ eq_normal (conj_nonneg _ hT) fun y => by
    rw [qf_conj, ← charFun_normal hT]
    exact MeasureTheory.charFun_map_linear _ A.toLinearMap y

theorem gaussianMeasure_map_linear (A : F →L[ℝ] F') (s : ℝ) :
    (gaussianMeasure F s).map A = normal (s ^ 2 • (A ∘L A.adjoint)) := by
  rw [← normal_smul_one, normal_map (smul_nonneg (sq_nonneg s) pos_one.nonneg), ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul]
  rfl

theorem normal_comp_adjoint (A : F →L[ℝ] F') : normal (A ∘L A.adjoint) = (gaussianMeasure F 1).map A := by
  simp [gaussianMeasure_map_linear]

theorem normal_conv (hT : 0 ≤ T) (hT' : 0 ≤ T') : normal T ∗ normal T' = normal (T + T') :=
  eq_normal (add_nonneg hT hT') fun y => by
    rw [charFun_conv, charFun_normal hT, charFun_normal hT', ← Complex.ofReal_mul, ← exp_add, qf_add, add_div, neg_add]

/-- PAPER. P04 Section 2.1: for `Σ ⪰ Σ₁`, a vector with distribution `𝒩_Σ` is the sum of independent vectors with
distributions `𝒩_Σ₁` and `𝒩_(Σ - Σ₁)`. -/
theorem normal_eq_conv (hT' : 0 ≤ T') (le : T' ≤ T) : normal T = normal T' ∗ normal (T - T') := by
  rw [normal_conv hT' (sub_nonneg.2 le), add_sub_cancel]

/-- A linear form of a sample is a Gaussian variable of width `√⟪v, T v⟫`. -/
theorem normal_map_inner (hT : 0 ≤ T) (v : F) : (normal T).map (⟪v, ·⟫_ℝ) = Common.realGaussian √(qf T v) := by
  rw [normal, Measure.map_map (by fun_prop) (by fun_prop), qf_eq_norm_sqrt hT, sqrt_sq (norm_nonneg _), ← one_mul ‖_‖,
    ← gaussianMeasure_map_inner]
  simp only [Function.comp_def, (sqrt_symm T).apply_clm]

instance (T : Op F) : (normal T).IsNegInvariant := ⟨by
  rw [Measure.neg, normal, Measure.map_map (by fun_prop) (by fun_prop)]
  conv_rhs => rw [← Measure.map_neg_eq_self (gaussianMeasure F 1), Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, map_neg]⟩

theorem integral_inner_sq_normal (hT : 0 ≤ T) (v : F) : ∫ x, ⟪v, x⟫_ℝ ^ 2 ∂normal T = qf T v / (2 * π) := by
  rw [← sq_sqrt (qf_nonneg hT v), ← integral_sq_realGaussian, ← normal_map_inner hT,
    integral_map (by fun_prop) (by fun_prop)]

/-! ## The density -/

theorem normal_eq_withDensity (hT : IsPositiveDefinite T) : normal T = volume.withDensity fun x =>
    .ofReal (rhoOp T x / √T.det) := by
  rw [normal, gaussMeasure_eq_withDensity one_pos]
  simp only [one_pow, div_one, ← rhoOp_sqrt hT]
  rw [map_withDensity_comp _ (f := fun y => .ofReal (rhoOp T y)) (by fun_prop) (by fun_prop),
    ← ContinuousLinearMap.coe_coe, Measure.map_linearMap_addHaar_eq_smul_addHaar _ hT.sqrt.det_pos.ne',
    withDensity_smul_measure, ← withDensity_smul _ (by fun_prop)]
  congr with x
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, div_eq_inv_mul, ← det_sqrt hT.nonneg,
    abs_of_pos hT.sqrt.det_pos]

theorem integral_normal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hT : IsPositiveDefinite T)
    (f : F → E) : ∫ x, f x ∂normal T = ∫ x, (rhoOp T x / √T.det) • f x := by
  rw [normal_eq_withDensity hT, integral_withDensity_ofReal (by fun_prop) fun _ => by positivity [hT.sqrt_det_pos]]

theorem integral_rhoOp (hT : IsPositiveDefinite T) : ∫ x, rhoOp T x = √T.det := by
  have h := integral_normal hT fun _ => (1 : ℝ)
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, integral_div] at h
  exact (div_eq_one_iff_eq (hT.sqrt_det_pos).ne').1 h.symm

theorem integrable_rhoOp (hT : IsPositiveDefinite T) : Integrable (rhoOp T) :=
  .of_integral_ne_zero (by rw [integral_rhoOp hT]; exact (hT.sqrt_det_pos).ne')

theorem normal_map_add (hT : IsPositiveDefinite T) (y : F) :
    (normal T).map (y + ·) = volume.withDensity fun x => .ofReal (rhoOp T (x - y) / √T.det) := by
  rw [normal_eq_withDensity hT, withDensity_map_add (by fun_prop)]
  simp only [neg_add_eq_sub]

/-! ## Dependence on the covariance -/

/-- A squared width that shrinks by a factor between `1 - e` and `1`. -/
theorem tv_normal_le (hT : IsPositiveDefinite T) {e : ℝ} (he : 0 ≤ e) (he' : e < 1) (lo : (1 - e) • T ≤ T')
    (hi : T' ≤ T) : (normal T').totalVariation (normal T) ≤ finrank ℝ F * e := by
  have least := hT.smul (sub_pos.2 he')
  have hT' := least.of_le lo
  have det_pos := hT.sqrt_det_pos
  have det_le : (1 - finrank ℝ F * e) * √T.det ≤ √T'.det :=
    calc _ ≤ (1 - e) ^ finrank ℝ F * √T.det := by
          gcongr
          simpa [sub_eq_add_neg] using one_add_mul_le_pow (a := -e) (by linarith) (finrank ℝ F)
      _ ≤ √((1 - e) • T).det := by
          rw [det_smul, sqrt_mul (pow_nonneg (by linarith) _)]
          gcongr
          exact le_sqrt_self_iff.2 (pow_le_one₀ (by linarith) (by linarith))
      _ ≤ _ := by
          rw [← integral_rhoOp least, ← integral_rhoOp hT']
          exact integral_mono (integrable_rhoOp least) (integrable_rhoOp hT') (rhoOp_mono least lo)
  refine Measure.tv_le_of_mul_real_le _ _ fun B hB => ?_
  have mass {T : Op F} (hT : IsPositiveDefinite T) : (normal T).real B = (∫ x in B, rhoOp T x) / √T.det := by
    rw [normal_eq_withDensity hT, measureReal_withDensity_ofReal (by fun_prop) (fun _ => by positivity) hB,
      integral_div]
  rw [mass hT, mass hT', mul_div_assoc', div_le_div_iff₀ hT'.sqrt_det_pos det_pos, mul_right_comm, mul_comm _ √T'.det]
  exact mul_le_mul det_le (setIntegral_mono (integrable_rhoOp hT').integrableOn (integrable_rhoOp hT).integrableOn
    (rhoOp_mono hT' hi)) (integral_nonneg fun x => (rhoOp_pos ..).le) (sqrt_nonneg _)

end QL
