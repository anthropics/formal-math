/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.Factor
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import QL.LinAlg.Matrix.Inverse

/-! # Bases that are orthonormal for a definite matrix -/

public section

namespace QL

open Matrix
open scoped ComplexOrder

variable {ι κ 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [RCLike 𝕜] {A : Matrix ι ι 𝕜}
  {P : Matrix ι κ 𝕜}

/-- The columns of `P` are a basis that is orthonormal for `A`. -/
structure IsFrame (A : Matrix ι ι 𝕜) (P : Matrix ι κ 𝕜) : Prop where
  orthonormal : Pᴴ * A * P = 1
  complete : P * (Pᴴ * A) = 1

theorem IsFrame.of_orthonormal {P : Matrix ι ι 𝕜} (h : Pᴴ * A * P = 1) : IsFrame A P := ⟨h, mul_eq_one_comm.1 h⟩

theorem isFrame_one_iff : IsFrame 1 P ↔ Pᴴ * P = 1 ∧ P * Pᴴ = 1 :=
  ⟨fun h => ⟨by simpa using h.orthonormal, by simpa using h.complete⟩,
    fun h => ⟨by simpa using h.1, by simpa using h.2⟩⟩

theorem exists_isFrame (hA : A.PosDef) : ∃ P : Matrix ι ι 𝕜, IsFrame A P := by
  obtain ⟨R, unit, rfl⟩ := hA.exists_conjTranspose_mul
  exact ⟨R⁻¹, .of_orthonormal (by rw [← mul_assoc, ← conjTranspose_mul, mul_assoc, mul_nonsing_inv R unit]; simp)⟩

namespace IsFrame

variable (h : IsFrame A P)
include h

theorem inv_eq : A⁻¹ = P * Pᴴ := inv_eq_left_inv ((Matrix.mul_assoc ..).trans h.complete)

theorem isUnit_det : IsUnit A.det := isUnit_det_of_left_inverse ((Matrix.mul_assoc ..).trans h.complete)

/-- A form from its matrix in the basis. -/
theorem conj_conj (M : Matrix ι ι 𝕜) : (Pᴴ * A)ᴴ * (Pᴴ * M * P) * (Pᴴ * A) = M := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h.complete, Matrix.mul_one, ← Matrix.mul_assoc, ← conjTranspose_mul,
    h.complete, conjTranspose_one, Matrix.one_mul]

theorem trace_inv_mul (M : Matrix ι ι 𝕜) : (A⁻¹ * M).trace = (Pᴴ * M * P).trace := by
  rw [h.inv_eq, Matrix.mul_assoc, trace_mul_comm]

variable {μ : Type*} [Fintype μ] [DecidableEq μ]

/-- The change of a frame by a unitary matrix. -/
theorem mul {U : Matrix κ μ 𝕜} (hU : IsFrame 1 U) : IsFrame A (P * U) := by
  obtain ⟨left, right⟩ := isFrame_one_iff.1 hU
  constructor <;> rw [conjTranspose_mul]
  · rw [Matrix.mul_assoc Uᴴ, Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc _ P, h.orthonormal, Matrix.one_mul, left]
  · rw [Matrix.mul_assoc Uᴴ, Matrix.mul_assoc P, ← Matrix.mul_assoc U, right, Matrix.one_mul, h.complete]

/-- The members of a frame in another order. -/
theorem comp (σ : μ ≃ κ) : IsFrame A (P.submatrix id σ) := by
  constructor <;> rw [conjTranspose_submatrix]
  · exact (congrArg (submatrix · σ σ) h.orthonormal).trans (submatrix_one_equiv σ)
  · exact (submatrix_mul_equiv P (Pᴴ * A) id σ id).trans h.complete

end IsFrame

/-! ## Real matrices -/

variable {G : Matrix ι ι ℝ} {W O : Matrix ι κ ℝ}

theorem IsFrame.of_left {O : Matrix ι ι ℝ} (h : Oᵀ * O = 1) : IsFrame 1 O := isFrame_one_iff.2 ⟨h, mul_eq_one_comm.1 h⟩

namespace IsFrame

variable (h : IsFrame 1 O)
include h

theorem left : Oᵀ * O = 1 := (isFrame_one_iff.1 h).1

theorem right : O * Oᵀ = 1 := (isFrame_one_iff.1 h).2

theorem eq_sum_col (x : ι → ℝ) : x = ∑ i, (Oᵀ *ᵥ x) i • O.col i := by
  conv_lhs => rw [← one_mulVec x, ← h.right, ← mulVec_mulVec, ← vecMul_transpose, vecMul_eq_sum]
  rfl

theorem dot (x : ι → ℝ) : x ⬝ᵥ x = ∑ i, (Oᵀ *ᵥ x) i ^ 2 := by
  simpa only [sq] using! (mulVec_dotProduct_mulVec (O := Oᵀ) h.right x x).symm

end IsFrame

/-- P01, proof of Lemma 17.2 (c): in a basis `b` that is orthonormal with respect to `G` the trace is the sum of the
`K(b_i, b_i)`. -/
theorem IsFrame.trace_inv_mul_eq_sum (h : IsFrame G W) (K : Matrix ι ι ℝ) : (G⁻¹ * K).trace = ∑ i, quad K (W.col i) :=
  (h.trace_inv_mul K).trans (trace_factor_eq_sum K Wᵀ)

omit [DecidableEq ι] [Fintype κ] in
theorem _root_.Matrix.orthonormal_col_iff [Finite κ] : (Orthonormal ℝ fun j => WithLp.toLp 2 (W.col j)) ↔ Wᵀ * W = 1 :=
  gram_eq_one_iff_orthonormal.symm.trans (Eq.congr_left (Matrix.ext fun _ _ => dotProduct_comm ..))

/-- P01, proof of Lemma 17.2 (c): a family that is orthonormal with respect to `G` extends to such a basis. -/
theorem exists_isFrame_extension (hG : G.PosDef) (hW : Wᵀ * G * W = 1) :
    ∃ (e : κ ↪ ι) (P : Matrix ι ι ℝ), IsFrame G P ∧ ∀ j, P.col (e j) = W.col j := by
  obtain ⟨R, hR, rfl⟩ : ∃ R : Matrix ι ι ℝ, IsUnit R.det ∧ G = Rᵀ * R := hG.exists_conjTranspose_mul
  have images : Orthonormal ℝ fun j => WithLp.toLp 2 ((R * W).col j) :=
    orthonormal_col_iff.2 (by simpa only [transpose_mul, Matrix.mul_assoc] using hW)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (by simpa using images.linearIndependent.fintype_card_le_finrank)
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ) (E := EuclideanSpace ℝ ι)
    (ι := ι) (by simp) (v := Function.extend e (fun j => WithLp.toLp 2 ((R * W).col j)) 0) (s := Set.range e) <| by
      convert images.comp (Equiv.ofInjective e e.injective).symm (Equiv.injective _) using 1
      ext1 ⟨_, j, rfl⟩
      simp [e.injective.extend_apply]
  have basis := (orthonormal_col_iff (W := (of fun i => (b i).ofLp)ᵀ)).1 b.orthonormal
  refine ⟨e, R⁻¹ * (of fun i => (b i).ofLp)ᵀ, .of_orthonormal ?_, fun j => ?_⟩
  · rwa [conjTranspose_eq_transpose_of_trivial, ← mul_assoc _ Rᵀ, ← transpose_mul, mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hR]
  · have column : (b (e j)).ofLp = R *ᵥ W.col j := by rw [hb _ ⟨j, rfl⟩, e.injective.extend_apply]; rfl
    exact (congrArg (R⁻¹ *ᵥ ·) column).trans (inv_mulVec_cancel R hR _)

end QL
