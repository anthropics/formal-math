/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Euclid.Gram
public import QL.Analysis.Matrix.Spectral
public import QL.Analysis.Operator.Form
import QL.LinAlg.Matrix.Inverse
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Transfer

/-! # The dictionary between operators and matrices

Order, determinant and inverse for any basis; products, trace and norm for an orthonormal basis; the operator of a
matrix. What depends on eigenvalues is proved for matrices and carried over by `matOf`. -/

public section

namespace QL.Euclid

open Matrix Module Operator
open scoped MatrixOrder InnerProductSpace Matrix.Norms.L2Operator

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι κ : Type} {Ω Ω' : Op V}

/-- The Gram matrix of the vectors `b_a` for the inner product given by `Ω`. -/
@[expose] noncomputable def gramOp (b : ι → V) : Op V →ₗ[ℝ] Matrix ι ι ℝ where
  toFun Ω := gramOn (form Ω) b
  map_add' _ _ := ext fun _ _ => inner_add_right ..
  map_smul' _ _ := ext fun _ _ => inner_smul_right ..

theorem continuous_dualCoords (b : ι → V) : Continuous (dualCoords (innerₗ V) b) :=
  continuous_pi fun a => (innerSL ℝ (b a)).continuous

section Family

variable (c : ι → V)

theorem gramOp_apply (Ω : Op V) (a d : ι) : gramOp c Ω a d = ⟪c a, Ω (c d)⟫_ℝ := rfl

variable [Fintype ι]

theorem quad_gramOp_sum (Ω : Op V) (x : ι → ℝ) : quad (gramOp c Ω) x = qf Ω (∑ a, x a • c a) := quad_gramOn ..

variable {c}

theorem posSemidef_gramOp (h : 0 ≤ Ω) (c : ι → V) : (gramOp c Ω).PosSemidef :=
  have h := ContinuousLinearMap.nonneg_iff_isPositive.1 h
  (posSemidef_gramOn fun _ _ => ((real_inner_comm ..).trans (h.isSymmetric _ _)).symm).2 fun x _ =>
    h.inner_nonneg_right x

/-- The Gram matrix of linear combinations. -/
theorem gramOp_comb {c' : κ → V} {T : Matrix κ ι ℝ} (h : ∀ a, c' a = ∑ d, T a d • c d) (Ω : Op V) :
    gramOp c' Ω = T * gramOp c Ω * Tᵀ := funext h ▸ gramOn_comb _ c T

/-- The conjugate of `Ω` by an operator that has the matrix `T` on the vectors `c a`. -/
theorem gramOp_conj [FiniteDimensional ℝ V] {S : Op V} {T : Matrix ι ι ℝ} (h : ∀ a, S (c a) = ∑ d, T a d • c d)
    (Ω : Op V) : gramOp c (conj S Ω) = T * gramOp c Ω * Tᵀ :=
  (ext fun _ _ => form_conj ..).trans (gramOp_comb h Ω)

end Family

/-! ## Bases -/

variable [Fintype ι] (b : Basis ι ℝ V)

theorem dualCoords_op (Ω : Op V) (x : V) : dualCoords (innerₗ V) b (Ω x) = gramOp b Ω *ᵥ b.repr x :=
  ((gramOn_mulVec ..).trans (by rw [b.sum_repr]; rfl)).symm

theorem inner_eq_dot_dualCoords (x y : V) : ⟪x, y⟫_ℝ = b.repr x ⬝ᵥ dualCoords (innerₗ V) b y := by
  conv_lhs => rw [← b.sum_repr x]
  exact apply_sum_smul (innerₗ V) ..

theorem isSymm_gramOp : (gramOp b Ω).IsSymm ↔ Ω.IsSymmetric := by
  refine ⟨fun h x y => ?_, fun h => .ext fun a c => (real_inner_comm ..).trans (h _ _)⟩
  change ⟪Ω x, y⟫_ℝ = ⟪x, Ω y⟫_ℝ
  rw [real_inner_comm, inner_eq_dot_dualCoords b, inner_eq_dot_dualCoords b, dualCoords_op, dualCoords_op]
  exact h.bilin_comm ..

theorem quad_gramOp (x : V) : quad (gramOp b Ω) (b.repr x) = qf Ω x := by rw [quad_gramOp_sum, b.sum_repr]

theorem posDef_gramOp : (gramOp b Ω).PosDef ↔ IsPositiveDefinite Ω := by
  refine ⟨fun h => ⟨(isSymm_form.2 ((isSymm_gramOp b).1 h.isSymm)).eq, fun x hx => ?_⟩,
    fun h => posDef_gramOn (fun _ _ => h.1 ..) b.linearIndependent fun x _ => h.pos x⟩
  exact (h.quad_pos (by simpa using hx)).trans_eq (quad_gramOp b x)

/-- The Loewner order. -/
theorem gramOp_le_iff : gramOp b Ω ≤ gramOp b Ω' ↔ Ω ≤ Ω' := by
  rw [Matrix.le_iff, ← map_sub, ← sub_nonneg (a := Ω')]
  refine ⟨fun h => ContinuousLinearMap.nonneg_iff_isPositive.2 ((ContinuousLinearMap.isPositive_iff _).2
    ⟨(isSymm_gramOp b).1 h.isSymm, fun x => ?_⟩), (posSemidef_gramOp · b)⟩
  exact (h.quad_nonneg _).trans_eq ((quad_gramOp b x).trans (real_inner_comm ..))

theorem isUnit_det_gramOp_one [DecidableEq ι] : IsUnit (gramOp b 1).det :=
  (posDef_gram_of_linearIndependent b.linearIndependent).isUnit_det

theorem dualCoords_bijective : Function.Bijective (dualCoords (innerₗ V) b) := by
  classical
  have coords_eq : ⇑(dualCoords (innerₗ V) b) = (gramOp b 1).mulVec ∘ b.equivFun :=
    funext (dualCoords_op b 1)
  have unit := (isUnit_iff_isUnit_det _).2 (isUnit_det_gramOp_one b)
  exact coords_eq ▸ Function.Bijective.comp ⟨mulVec_injective_of_isUnit unit, mulVec_surjective_iff_isUnit.2 unit⟩
    b.equivFun.bijective

variable [DecidableEq ι]

private theorem gramOp_eq (Ω : Op V) : gramOp b Ω = gramOp b 1 * LinearMap.toMatrix b b Ω := by
  ext a c
  exact (congrFun (dualCoords_op b 1 (Ω (b c))) a).trans
    (by simp [mulVec, Matrix.mul_apply, dotProduct, LinearMap.toMatrix_apply])

theorem det_gramOp (Ω : Op V) : (gramOp b Ω).det = (gramOp b 1).det * Ω.det := by
  rw [gramOp_eq, Matrix.det_mul, LinearMap.det_toMatrix]

theorem trace_inv_mul_gramOp [FiniteDimensional ℝ V] (Ω : Op V) :
    ((gramOp b 1)⁻¹ * gramOp b Ω).trace = tr Ω := by
  rw [gramOp_eq b Ω, nonsing_inv_mul_cancel_left _ _ (isUnit_det_gramOp_one b), tr_eq,
    LinearMap.trace_eq_matrix_trace ℝ b]

variable [FiniteDimensional ℝ V]

/-- An operator is determined by its Gram matrix, and every matrix occurs. -/
@[expose] noncomputable def gramOpEquiv : Op V ≃L[ℝ] Matrix ι ι ℝ :=
  LinearEquiv.toContinuousLinearEquiv <| .ofBijective (gramOp b)
    ⟨fun _ _ e => le_antisymm ((gramOp_le_iff b).1 e.le) ((gramOp_le_iff b).1 e.ge),
      fun M => ⟨(toLin b b ((gramOp b 1)⁻¹ * M)).toContinuousLinearMap, by
        rw [gramOp_eq, LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix_toLin,
          mul_nonsing_inv_cancel_left _ _ (isUnit_det_gramOp_one b)]⟩⟩

@[simp] theorem coe_gramOpEquiv : ⇑(gramOpEquiv b) = gramOp b := rfl

theorem gramOp_inverse (Ω : Op V) : gramOp b (inv Ω) = gramOp b 1 * (gramOp b Ω)⁻¹ * gramOp b 1 := by
  let φ := (Module.End.toContinuousLinearMap (𝕜 := ℝ) V).symm.trans (LinearMap.toMatrixAlgEquiv b)
  rw [gramOp_eq b Ω, Matrix.mul_inv_rev, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ (isUnit_det_gramOp_one b),
    gramOp_eq]
  exact congrArg _ (map_ringInverse φ (MulEquiv.isUnit_map φ).1)

theorem inner_inverse (Ω : Op V) (x y : V) :
    ⟪x, inv Ω y⟫_ℝ = dualCoords (innerₗ V) b x ⬝ᵥ (gramOp b Ω)⁻¹ *ᵥ dualCoords (innerₗ V) b y := by
  have coords (z : V) : dualCoords (innerₗ V) b z = gramOp b 1 *ᵥ b.repr z := dualCoords_op b 1 z
  rw [inner_eq_dot_dualCoords b, dualCoords_op, gramOp_inverse, coords x, coords y, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose, ((isSymm_gramOp b).2 .id).eq]

/-! ## Orthonormal bases: the Gram matrix is the matrix -/

variable (o : OrthonormalBasis ι ℝ V)

theorem matOf_eq (Ω : Op V) : matOf o Ω = gramOp o.toBasis Ω :=
  ext (LinearMap.toMatrixOrthonormal_apply_apply o Ω.toLinearMap)

theorem matOf_le_iff : matOf o Ω ≤ matOf o Ω' ↔ Ω ≤ Ω' := by rw [matOf_eq, matOf_eq, gramOp_le_iff]

theorem posSemidef_matOf : (matOf o Ω).PosSemidef ↔ 0 ≤ Ω := by
  rw [← matOf_le_iff o, map_zero, nonneg_iff_posSemidef]

theorem posDef_matOf : (matOf o Ω).PosDef ↔ IsPositiveDefinite Ω := by rw [matOf_eq, posDef_gramOp]

theorem det_matOf (Ω : Op V) : (matOf o Ω).det = Ω.det := LinearMap.det_toMatrix o.toBasis Ω.toLinearMap

theorem norm_matOf (Ω : Op V) : ‖matOf o Ω‖ = ‖Ω‖ := by
  rw [← Ω.opNorm_comp_linearIsometryEquiv o.repr.symm, ← ContinuousLinearMap.opNorm_linearIsometryEquiv_comp o.repr,
    cstar_norm_def]
  congr 1
  ext x i
  simpa [matOf_eq, o.repr_apply_apply, funext (o.coe_toBasis_repr_apply _)] using
    congrFun (dualCoords_op o.toBasis Ω (o.repr.symm x)).symm i

theorem matOf_inv (Ω : Op V) : matOf o (inv Ω) = (matOf o Ω)⁻¹ := map_ringInverse _ (MulEquiv.isUnit_map _).1

end QL.Euclid

/-! ## The operator of a matrix -/

namespace Matrix

open QL QL.Operator QL.Euclid
open scoped InnerProductSpace

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] {S : Matrix ι ι ℝ}

omit [DecidableEq ι] in
@[simp] theorem op_apply (A : Matrix ι κ ℝ) (x : EuclideanSpace ℝ κ) : op A x = lin A x := rfl

theorem adjoint_op (A : Matrix ι κ ℝ) : (op A).adjoint = op Aᵀ :=
  ContinuousLinearMap.coe_injective (adjoint_lin A)

omit [DecidableEq ι] in
theorem op_mul {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix ι κ ℝ) (B : Matrix κ μ ℝ) :
    op (A * B) = op A ∘L op B := ContinuousLinearMap.coe_injective (lin_comp A B).symm

theorem op_one : op (1 : Matrix ι ι ℝ) = 1 := ContinuousLinearMap.ext fun x => by simp

theorem qf_op (S : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : qf (op S) x = quad S x := (quad_eq_inner x S).symm

/-- The matrix of `op A` in the standard basis is `A`. -/
theorem matOf_op (A : Matrix ι ι ℝ) : matOf (EuclideanSpace.basisFun ι ℝ) (op A) = A := by
  ext
  simp [matOf_eq, gramOp_apply, lin_single, EuclideanSpace.inner_single_left]

theorem PosSemidef.op_nonneg (hS : S.PosSemidef) : 0 ≤ op S := (posSemidef_matOf _).1 ((matOf_op S).symm ▸ hS)

theorem PosDef.pos_op (hS : S.PosDef) : IsPositiveDefinite (op S) := (posDef_matOf _).1 ((matOf_op S).symm ▸ hS)

theorem inv_op (S : Matrix ι ι ℝ) : Operator.inv (op S) = op S⁻¹ :=
  EquivLike.injective (matOf (EuclideanSpace.basisFun ι ℝ)) (by rw [matOf_inv, matOf_op, matOf_op])

end Matrix
