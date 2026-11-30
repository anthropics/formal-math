/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Normal
import QL.Prob.Measure.Density
import QL.LinAlg.Euclid.Norm
import QL.LinAlg.Matrix.Select

/-! # Gaussian vectors whose squared width is a matrix -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Matrix Real WithLp Common Operator
open scoped InnerProductSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {S S' : Matrix ι ι ℝ}

theorem rhoOp_op (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : rhoOp (op S) x = exp (-π * quad S⁻¹ x) := by
  rw [rhoOp, inv_op, qf_op]

/-- The centered Gaussian vector with the covariance matrix `S / (2π)`. -/
@[expose] noncomputable def normalVec (S : Matrix ι ι ℝ) : Measure (ι → ℝ) := (normal (op S)).map ofLp

instance (S : Matrix ι ι ℝ) : IsProbabilityMeasure (normalVec S) := by
  unfold normalVec
  infer_instance

theorem normalVec_map_toLp (S : Matrix ι ι ℝ) : (normalVec S).map (toLp 2) = normal (op S) := by
  rw [normalVec, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

theorem normal_op (hS : S.PosSemidef) : normal (op S) = multivariateGaussian 0 ((2 * π)⁻¹ • S) :=
  (eq_normal hS.op_nonneg fun y => by
    rw [charFun_multivariateGaussian (hS.smul (by positivity)), qf_op, quad_apply, smul_mulVec, dotProduct_smul]
    simp only [inner_zero_right, smul_eq_mul]
    push_cast
    ring_nf).symm

theorem integral_cexp_normalVec (hS : S.PosSemidef) (t : ι → ℝ) :
    ∫ x, Complex.exp ((t ⬝ᵥ x : ℝ) * Complex.I) ∂normalVec S = Real.exp (-(quad S t / (4 * π))) := by
  have h := charFun_normal hS.op_nonneg (toLp 2 t)
  rw [charFun_apply, qf_op] at h
  rw [normalVec, integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop)), ← h]
  simp only [EuclideanSpace.inner_eq_dot, dotProduct_comm]

/-- A finite measure is `normalVec S` as soon as it has the characteristic function. -/
theorem eq_normalVec {μ : Measure (ι → ℝ)} [IsFiniteMeasure μ] (hS : S.PosSemidef)
    (h : ∀ t, ∫ x, Complex.exp ((t ⬝ᵥ x : ℝ) * Complex.I) ∂μ = Real.exp (-(quad S t / (4 * π)))) : μ = normalVec S := by
  refine (MeasurableEquiv.toLp 2 _).map_measurableEquiv_injective ?_
  refine (eq_normal hS.op_nonneg fun y => ?_).trans (normalVec_map_toLp S).symm
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop), qf_op, ← h]
  simp only [EuclideanSpace.inner_eq_dot, dotProduct_comm, MeasurableEquiv.toLp_apply]

theorem normalVec_map (hS : S.PosSemidef) (E : Matrix κ ι ℝ) :
    (normalVec S).map (E *ᵥ ·) = normalVec (E * S * Eᵀ) := by
  rw [normalVec, normalVec, Matrix.mul_assoc, op_mul, op_mul, ← adjoint_op, ← normal_map hS.op_nonneg,
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The marginal distributions. -/
theorem normalVec_comp (hS : S.PosSemidef) (e : κ → ι) : (normalVec S).map (· ∘ e) = normalVec (S.submatrix e e) := by
  rw [← submatrix_one_conj, ← normalVec_map hS]
  congr 1
  ext x i
  simp [mulVec, dotProduct, one_apply]

theorem normalVec_smul_one (s : ℝ) : normalVec (s ^ 2 • (1 : Matrix ι ι ℝ)) = Measure.pi fun _ => realGaussian s := by
  rw [normalVec, map_smul, op_one, normal_smul_one, gaussianMeasure_eq_pi, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

theorem normalVec_one : normalVec (1 : Matrix ι ι ℝ) = Measure.pi fun _ => realGaussian 1 := by
  simpa using normalVec_smul_one (ι := ι) 1

omit [DecidableEq κ] in
/-- The law of `B g` for a standard vector `g` depends on `B Bᵀ` only. -/
theorem pi_realGaussian_map_mulVec (B : Matrix ι κ ℝ) :
    (Measure.pi fun _ => realGaussian 1).map (B *ᵥ ·) = normalVec (B * Bᵀ) := by
  classical
  rw [← normalVec_one, normalVec_map .one, Matrix.mul_one]

theorem normalVec_diagonal (w : ι → ℝ) :
    normalVec (diagonal fun i => w i ^ 2) = Measure.pi fun i => realGaussian (w i) := by
  have scale := Measure.pi_map_pi (μ := fun _ : ι => realGaussian 1) (f := fun i x => w i * x) (by fun_prop)
  simp only [realGaussian_map_const_mul, mul_one] at scale
  simpa [← scale, sq, funext (mulVec_diagonal w _)] using (pi_realGaussian_map_mulVec (diagonal w)).symm

theorem normalVec_eq_withDensity (hS : S.PosDef) :
    normalVec S = volume.withDensity fun y => .ofReal (exp (-π * quad S⁻¹ y) / √S.det) := by
  have h := map_withDensity_comp (volume : Measure (EuclideanSpace ℝ ι)) (measurable_ofLp 2 (ι → ℝ))
    (f := fun y => .ofReal (exp (-π * quad S⁻¹ y) / √S.det)) (by simp only [quad_apply, dotProduct]; fun_prop)
  rw [← (PiLp.volume_preserving_ofLp ι).map_eq, ← h, normalVec, normal_eq_withDensity hS.pos_op,
    show (op S).det = S.det from det_lin S]
  simp only [rhoOp_op]

/-- The sum of independent vectors. -/
theorem normalVec_add (hS : S.PosSemidef) (hS' : S'.PosSemidef) :
    ((normalVec S).prod (normalVec S')).map (fun p => p.1 + p.2) = normalVec (S + S') := by
  rw [normalVec, normalVec, normalVec, map_add, ← normal_conv hS.op_nonneg hS'.op_nonneg,
    Measure.conv, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The blocks of a vector whose parameter is block diagonal are independent. -/
theorem normalVec_blocks {D : Matrix κ κ ℝ} (hS : S.PosSemidef) (hD : D.PosSemidef) :
    ((normalVec S).prod (normalVec D)).map (fun p => Sum.elim p.1 p.2) = normalVec (fromBlocks S 0 0 D) := by
  have hm : Measurable fun p : (ι → ℝ) × (κ → ℝ) => Sum.elim p.1 p.2 :=
    .of_eval fun i => by rcases i with i | i <;> simp <;> fun_prop
  refine eq_normalVec (hS.fromBlocks hD) fun t => ?_
  have split (x : ι → ℝ) (y : κ → ℝ) : Complex.exp ((t ⬝ᵥ Sum.elim x y : ℝ) * Complex.I) =
      Complex.exp ((t ∘ .inl ⬝ᵥ x : ℝ) * Complex.I) * Complex.exp ((t ∘ .inr ⬝ᵥ y : ℝ) * Complex.I) := by
    simp [dotProduct, add_mul, Complex.exp_add]
  rw [integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  simp only [split]
  rw [integral_prod_mul (fun x => Complex.exp ((t ∘ .inl ⬝ᵥ x : ℝ) * Complex.I))
      fun y => Complex.exp ((t ∘ .inr ⬝ᵥ y : ℝ) * Complex.I), integral_cexp_normalVec hS, integral_cexp_normalVec hD,
    ← Complex.ofReal_mul, ← Real.exp_add, ← Sum.elim_comp_inl_inr t, quad_fromBlocks]
  congr 2
  simp
  ring

end QL
