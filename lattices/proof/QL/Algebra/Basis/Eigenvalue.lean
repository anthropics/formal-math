/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.Analysis.Complex.Basic
import QL.LinAlg.Matrix.Gershgorin
import QL.LinAlg.Field.Rank

/-! # The values of the homomorphisms of an algebra to a field are eigenvalues of the multiplications -/

public section

namespace QL

open Module Matrix Polynomial

variable {R A F ι κ : Type} [CommRing R] [CommRing A] [Algebra R A] [Field F] [Algebra R F] [Fintype ι]
  (b : Basis ι R A)

theorem map_eq_sum_repr (ψ : A →ₐ[R] F) (x : A) : ψ x = ∑ j, algebraMap R F (b.repr x j) * ψ (b j) := by
  conv_lhs => rw [← b.sum_repr x]
  simp [Algebra.smul_def]

variable [DecidableEq ι]

/-- The values at the basis form a left eigenvector of the multiplication by `x`. -/
theorem vecMul_leftMulMatrix (ψ : A →ₐ[R] F) (x : A) :
    (fun j => ψ (b j)) ᵥ* (Algebra.leftMulMatrix b x).map (algebraMap R F) = ψ x • fun j => ψ (b j) := by
  ext j
  simpa [vecMul, dotProduct, Algebra.leftMulMatrix_eq_repr_mul, mul_comm] using (map_eq_sum_repr b ψ (x * b j)).symm

/-- A row sum of the matrix of the multiplication bounds the eigenvalue `ψ x`. -/
theorem norm_map_le_of_rows [Algebra R ℂ] (ψ : A →ₐ[R] ℂ) {x : A} {c : ℝ}
    (rows : ∀ l, ∑ j, ‖algebraMap R ℂ (Algebra.leftMulMatrix b x l j)‖ ≤ c) : ‖ψ x‖ ≤ c := by
  set M := (Algebra.leftMulMatrix b x).map (algebraMap R ℂ)
  have values_ne : (fun j => ψ (b j)) ≠ 0 := fun zero => by simpa [congrFun zero] using map_eq_sum_repr b ψ 1
  have left : (fun j => ψ (b j)) ᵥ* (M - ψ x • 1) = 0 := by
    rw [vecMul_sub, vecMul_smul, vecMul_one, vecMul_leftMulMatrix, sub_self]
  obtain ⟨w, ne, right⟩ := exists_mulVec_eq_zero_iff.2 (exists_vecMul_eq_zero_iff.1 ⟨_, values_ne, left⟩)
  rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at right
  exact norm_le_of_hasEigenvalue (End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.2 right, ne⟩) rows

/-! ## As many homomorphisms as the rank, which separate the points -/

variable [Fintype κ] {ψ : κ → A →ₐ[R] F} (card : Fintype.card κ = Fintype.card ι)
  (indep : LinearIndependent F (of fun k j => ψ k (b j)).col)
include card indep

theorem charpoly_leftMulMatrix_eq_prod (x : A) :
    (Algebra.leftMulMatrix b x).charpoly.map (algebraMap R F) = ∏ k, (X - C (ψ k x)) := by
  classical
  set V : Matrix κ ι F := of fun k j => ψ k (b j)
  obtain ⟨Q, left⟩ := exists_mul_eq_one_of_col indep
  have right := (mul_eq_one_comm_of_card_eq _ _ _ card.symm).1 left
  have eigen : V * (Algebra.leftMulMatrix b x).map (algebraMap R F) = diagonal (fun k => ψ k x) * V :=
    Matrix.ext fun k j => (congrFun (vecMul_leftMulMatrix b (ψ k) x) j).trans (diagonal_mul (fun k => ψ k x) V k j).symm
  have swap := charpoly_mul_comm' Q (diagonal (fun k => ψ k x) * V)
  rw [Matrix.mul_assoc, right, Matrix.mul_one, card, ← eigen, ← Matrix.mul_assoc, left, Matrix.one_mul,
    charpoly_diagonal, Matrix.charpoly_map] at swap
  exact mul_left_cancel₀ (pow_ne_zero _ X_ne_zero) swap

theorem trace_eq_sum_of_indep (x : A) : algebraMap R F (Algebra.trace R A x) = ∑ k, ψ k x := by
  have next := congrArg nextCoeff (charpoly_leftMulMatrix_eq_prod b card indep x)
  rw [← Matrix.charpoly_map, prod_X_sub_C_nextCoeff, ← neg_eq_iff_eq_neg, ← trace_eq_neg_charpoly_nextCoeff] at next
  rw [Algebra.trace_eq_matrix_trace b, AddMonoidHom.map_trace, next]

theorem norm_eq_prod_of_indep (x : A) : algebraMap R F (Algebra.norm R x) = ∏ k, ψ k x := by
  have at_zero := congrArg (eval 0) (charpoly_leftMulMatrix_eq_prod b card indep x)
  rw [eval_prod, ← coeff_zero_eq_eval_zero, ← Matrix.charpoly_map] at at_zero
  rw [Algebra.norm_eq_matrix_det b, RingHom.map_det, RingHom.mapMatrix_apply, det_eq_sign_charpoly_coeff, at_zero]
  simp [Finset.prod_neg, card, ← mul_assoc, ← mul_pow]

end QL
