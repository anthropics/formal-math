/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Inner

/-! # Families of forms on `⨁_v ℝ^ι`, in a basis of the sum (P01, before Lemma 19.2)

A family `(F_v)` of forms is the form `mean_v F_v` on the sum, a family `(u_v)` of functionals the functional
`mean_v u_v`. Here they are read in a basis `e` of the sum. -/

public section

namespace QL

open Matrix Module

variable {V ι κ : Type*} [Fintype V] [Fintype ι]

/-- The values of `mean_v u_v` on the family `e`. -/
@[expose] noncomputable def blockVal (u : V → ι → ℝ) (e : κ → V → ι → ℝ) : κ → ℝ :=
  fun j => (∑ v, u v ⬝ᵥ e j v) / Fintype.card V

/-- The form `mean_v F_v`. -/
@[expose] noncomputable def meanForm (F : V → Matrix ι ι ℝ) : LinearMap.BilinForm ℝ (V → ι → ℝ) :=
  (Fintype.card V : ℝ)⁻¹ • ∑ v, (F v).bilin.comp (.proj v) (.proj v)

theorem meanForm_apply (F : V → Matrix ι ι ℝ) (x y : V → ι → ℝ) :
    meanForm F x y = (∑ v, (F v).bilin (x v) (y v)) / Fintype.card V := by
  simp [meanForm, LinearMap.sum_apply, div_eq_inv_mul]

/-- The Gram matrix of `mean_v F_v` on the family `e`. -/
noncomputable abbrev blockGram (F : V → Matrix ι ι ℝ) (e : κ → V → ι → ℝ) : Matrix κ κ ℝ := gramOn (meanForm F) e

/-- The coordinates of the family `e`, as the columns of a matrix. -/
private def coordMat (e : κ → V → ι → ℝ) : Matrix (ι × V) κ ℝ := .of fun p j => e j p.2 p.1

private theorem dotProduct_uncurry (a b : V → ι → ℝ) :
    (fun p : ι × V => a p.2 p.1) ⬝ᵥ (fun p => b p.2 p.1) = ∑ v, a v ⬝ᵥ b v := by
  simp only [dotProduct, Fintype.sum_prod_type_right]

private theorem bilin_blockDiagonal [DecidableEq V] (F : V → Matrix ι ι ℝ) (a b : V → ι → ℝ) :
    (blockDiagonal F).bilin (fun p => a p.2 p.1) (fun p => b p.2 p.1) = ∑ v, (F v).bilin (a v) (b v) := by
  simp only [bilin_apply, ← dotProduct_uncurry a fun v => F v *ᵥ b v]
  refine congrArg (_ ⬝ᵥ ·) (funext fun p => ?_)
  simp [mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply]

private theorem blockGram_eq [DecidableEq V] (F : V → Matrix ι ι ℝ) (e : κ → V → ι → ℝ) :
    blockGram F e = (Fintype.card V : ℝ)⁻¹ • ((coordMat e)ᵀ * blockDiagonal F * coordMat e) := by
  ext j l
  rw [blockGram, gramOn_apply, meanForm_apply, ← bilin_blockDiagonal, Matrix.smul_apply, Matrix.mul_assoc,
    div_eq_inv_mul]
  rfl

private theorem blockVal_eq (u : V → ι → ℝ) (e : κ → V → ι → ℝ) :
    blockVal u e = (Fintype.card V : ℝ)⁻¹ • (coordMat e)ᵀ *ᵥ fun p => u p.2 p.1 := by
  ext j
  rw [blockVal, ← dotProduct_uncurry, dotProduct_comm, div_eq_inv_mul]
  rfl

variable [Fintype κ]

omit [Fintype V] [Fintype ι] in
private theorem coordMat_mulVec (e : κ → V → ι → ℝ) (x : κ → ℝ) :
    coordMat e *ᵥ x = fun p => (∑ j, x j • e j) p.2 p.1 := by
  ext p
  simp [coordMat, mulVec, dotProduct, mul_comm]

theorem quad_blockGram (F : V → Matrix ι ι ℝ) (e : κ → V → ι → ℝ) (x : κ → ℝ) :
    quad (blockGram F e) x = (∑ v, quad (F v) ((∑ j, x j • e j) v)) / Fintype.card V := by
  rw [quad_gramOn, meanForm_apply]
  rfl

theorem blockVal_dotProduct (u : V → ι → ℝ) (e : κ → V → ι → ℝ) (x : κ → ℝ) :
    blockVal u e ⬝ᵥ x = (∑ v, u v ⬝ᵥ (∑ j, x j • e j) v) / Fintype.card V := by
  rw [blockVal_eq, smul_dotProduct, mulVec_transpose, ← dotProduct_mulVec, coordMat_mulVec, dotProduct_uncurry,
    div_eq_inv_mul, smul_eq_mul]

variable {S : V → Matrix ι ι ℝ}

theorem posDef_blockGram [Nonempty V] (hS : ∀ v, (S v).PosDef) {e : κ → V → ι → ℝ} (he : LinearIndependent ℝ e) :
    (blockGram S e).PosDef := by
  refine IsInner.posDef ⟨fun x y => ?_, fun x hx => ?_⟩ he
  · simp only [meanForm_apply, (hS _).isSymm.bilin_comm (x _)]
  obtain ⟨v, hv⟩ := Function.ne_iff.1 hx
  rw [meanForm_apply]
  exact div_pos (Finset.sum_pos' (fun w _ => Matrix.PosSemidef.quad_nonneg (hS w).posSemidef _)
    ⟨v, Finset.mem_univ v, (hS v).quad_pos hv⟩) (Nat.cast_pos.2 Fintype.card_pos)

variable [DecidableEq ι] [DecidableEq κ] (e : Basis κ ℝ (V → ι → ℝ))

omit [DecidableEq ι] [DecidableEq κ] in
private theorem nonempty_equiv (e : Basis κ ℝ (V → ι → ℝ)) : Nonempty (κ ≃ ι × V) := by
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp [← finrank_eq_card_basis e, Module.finrank_pi_fintype, mul_comm]

private theorem exists_coordMat_inv [DecidableEq V] :
    ∃ Ψ : Matrix κ (ι × V) ℝ, Ψ * coordMat e = 1 ∧ coordMat e * Ψ = 1 := by
  have h : coordMat e * (of fun j p => e.repr (Pi.single p.2 (Pi.single p.1 1)) j : Matrix κ (ι × V) ℝ) = 1 := by
    ext p q
    refine (congrFun (coordMat_mulVec e _) p).trans ?_
    simp only [of_apply, e.sum_repr, Pi.single_apply, one_apply, Prod.ext_iff, ite_apply, Pi.zero_apply]
    grind
  obtain ⟨σ⟩ := nonempty_equiv e
  exact ⟨_, (mul_eq_one_comm_of_equiv σ).2 h, h⟩

private theorem inv_blockGram [Nonempty V] [DecidableEq V] (hS : ∀ v, (S v).PosDef) {Ψ : Matrix κ (ι × V) ℝ}
    (left : Ψ * coordMat e = 1) (right : coordMat e * Ψ = 1) :
    (blockGram S e)⁻¹ = (Fintype.card V : ℝ) • (Ψ * blockDiagonal (fun v => (S v)⁻¹) * Ψᵀ) := by
  refine inv_eq_left_inv ?_
  have blocks : blockDiagonal (fun v => (S v)⁻¹) * blockDiagonal S = 1 := by
    rw [← blockDiagonal_mul, ← blockDiagonal_one]
    exact congrArg _ (funext fun v => nonsing_inv_mul _ (hS v).isUnit_det)
  rw [blockGram_eq, Matrix.smul_mul, Matrix.mul_smul, smul_inv_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Ψᵀ, ← transpose_mul, right, transpose_one, Matrix.one_mul,
    ← Matrix.mul_assoc _ _ (coordMat e), blocks, Matrix.one_mul, left]

/-- The relative trace, computed in a basis adapted to the sum. -/
theorem trace_blockGram [Nonempty V] (hS : ∀ v, (S v).PosDef) (H : V → Matrix ι ι ℝ) :
    ((blockGram S e)⁻¹ * blockGram H e).trace = ∑ v, ((S v)⁻¹ * H v).trace := by
  classical
  obtain ⟨Ψ, left, right⟩ := exists_coordMat_inv e
  rw [inv_blockGram e hS left right, blockGram_eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_inv_smul₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← trace_blockDiagonal, blockDiagonal_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Ψᵀ, ← transpose_mul, right, transpose_one, Matrix.one_mul, trace_mul_comm]
  simp only [Matrix.mul_assoc, right, Matrix.mul_one]

theorem det_blockGram (S : V → Matrix ι ι ℝ) :
    (blockGram S e).det = (blockGram (fun _ => (1 : Matrix ι ι ℝ)) e).det * ∏ v, (S v).det := by
  classical
  obtain ⟨σ⟩ := nonempty_equiv e
  have h (F : V → Matrix ι ι ℝ) : ((coordMat e)ᵀ * blockDiagonal F * coordMat e).det =
      ((coordMat e).submatrix σ id).det ^ 2 * ∏ v, (F v).det := by
    rw [← submatrix_id_id (_ * _ * coordMat e), ← submatrix_mul_equiv _ _ _ σ, ← submatrix_mul_equiv _ _ _ σ, det_mul,
      det_mul, det_submatrix_equiv_self, det_blockDiagonal, ← transpose_submatrix, det_transpose]
    ring
  simp [blockGram_eq, h, mul_assoc]

/-- The dual form at `mean_v u_v` is `mean_v S_v⁻¹(u_v, u_v)`. -/
theorem quad_inv_blockGram [Nonempty V] (hS : ∀ v, (S v).PosDef) (u : V → ι → ℝ) :
    quad (blockGram S e)⁻¹ (blockVal u e) = (∑ v, quad (S v)⁻¹ (u v)) / Fintype.card V := by
  classical
  obtain ⟨Ψ, left, right⟩ := exists_coordMat_inv e
  rw [inv_blockGram e hS left right, blockVal_eq, quad_smul_vec, map_smul, Pi.smul_apply, smul_eq_mul, quad_mul_mul,
    ← mulVec_transpose, mulVec_mulVec, ← transpose_mul, right, transpose_one, one_mulVec, ← bilin_self,
    bilin_blockDiagonal]
  simp only [bilin_self]
  field_simp

end QL
