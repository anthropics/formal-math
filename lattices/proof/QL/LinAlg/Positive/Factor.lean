/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.Order

/-! # Factors `Rᴴ R` and square roots of positive matrices; traces of products -/

public section

namespace Matrix

open scoped MatrixOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A A' B : Matrix ι ι ℝ}

open scoped ComplexOrder in
theorem PosSemidef.exists_conjTranspose_mul {𝕜 : Type*} [RCLike 𝕜] {G : Matrix ι ι 𝕜} (h : G.PosSemidef) :
    ∃ R : Matrix ι ι 𝕜, G = Rᴴ * R :=
  CStarAlgebra.nonneg_iff_eq_star_mul_self.1 h.nonneg

open scoped ComplexOrder in
theorem PosDef.exists_conjTranspose_mul {𝕜 : Type*} [RCLike 𝕜] {G : Matrix ι ι 𝕜} (h : G.PosDef) :
    ∃ R : Matrix ι ι 𝕜, IsUnit R.det ∧ G = Rᴴ * R := by
  obtain ⟨R, rfl⟩ := h.posSemidef.exists_conjTranspose_mul
  exact ⟨R, (isUnit_iff_isUnit_det R).1 (isUnit_of_mul_isUnit_right h.isUnit), rfl⟩

section
open scoped ComplexOrder

variable {𝕜 M F : Type*} [RCLike 𝕜] [Monoid M] [Star M] [FunLike F M (Matrix ι ι 𝕜)] [MonoidHomClass F M (Matrix ι ι 𝕜)]
  (f : F) (star_eq : ∀ a, f (star a) = (f a)ᴴ) {a : M}
include star_eq

/-- A map that keeps products and the adjoint maps the elements `b* b` to semidefinite matrices, … -/
theorem posSemidef_map_of_eq_star_mul (h : ∃ b, a = star b * b) : (f a).PosSemidef := by
  obtain ⟨b, rfl⟩ := h
  rw [map_mul, star_eq]
  exact posSemidef_conjTranspose_mul_self _

/-- … and the invertible ones among them to definite matrices. -/
theorem posDef_map_of_eq_star_mul (h : ∃ b, a = star b * b) (unit : IsUnit a) : (f a).PosDef :=
  (posSemidef_map_of_eq_star_mul f star_eq h).posDef_iff_isUnit.2 (unit.map f)

end

theorem PosSemidef.sqrt_mul_transpose (h : A.PosSemidef) : CFC.sqrt A * (CFC.sqrt A)ᵀ = A := by
  rw [(nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isSymm.eq, CFC.sqrt_mul_sqrt_self A h.nonneg]

theorem PosDef.sqrt_det_pos (h : A.PosDef) : 0 < √A.det := Real.sqrt_pos.2 h.det_pos

theorem PosDef.isUnit_det_sqrt (h : A.PosDef) : IsUnit (CFC.sqrt A).det :=
  isUnit_of_mul_isUnit_left (y := (CFC.sqrt A)ᵀ.det)
    (by rw [← det_mul, h.posSemidef.sqrt_mul_transpose]; exact h.isUnit_det)

theorem trace_mul_nonneg (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨R, rfl⟩ := hB.exists_conjTranspose_mul
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hA.conj R).trace_nonneg

theorem trace_mul_mono (h : A ≤ A') (hB : B.PosSemidef) : (A * B).trace ≤ (A' * B).trace := by
  simpa [Matrix.sub_mul] using trace_mul_nonneg (le_iff.1 h) hB

theorem trace_mul_mono_right (hB : B.PosSemidef) (h : A ≤ A') : (B * A).trace ≤ (B * A').trace := by
  simpa [Matrix.mul_sub] using trace_mul_nonneg hB (le_iff.1 h)

end Matrix
