/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Metric.Basic
import QL.LinAlg.Positive.Hermitian
import QL.LinAlg.Field.Factor
import QL.NumberField.Place.Span
import QL.LinAlg.Matrix.Dot

/-! # The quotient metric (P01 Definition 10.3 (b)) -/

public section

namespace QL.Metric

open Matrix
open scoped ComplexOrder

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι κ σ τ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (h : Metric E ι 𝕜)
  {B : Matrix κ ι E} (hB : Function.Surjective B.mulVec) {v : Place E 𝕜}
include hB

theorem posDef_pushForward_inv (v : Place E 𝕜) : (B.map v * (h.gram v)⁻¹ * (B.map v)ᴴ).PosDef := by
  have pos := ((h.dualMetric.pullBack Bᵀ (injective_transpose_mulVec hB)).posDef v).transpose
  simp only [dualMetric, pullBack, transpose_mul, transpose_transpose, ← Matrix.mul_assoc] at pos
  exact pos

variable [DecidableEq κ]

/-- Every class modulo `ker B` has a representative that is orthogonal to `ker B`. -/
theorem exists_lift (u : κ → 𝕜) :
    ∃ x, B.map v *ᵥ x = u ∧ (∀ z, B.map v *ᵥ z = 0 → h.form v z x = 0) ∧ (star v = v → star u = u → star x = x) := by
  have hu := ((h.pushForward B hB).posDef v).isUnit
  rw [gram_pushForward, isUnit_nonsing_inv_iff, isUnit_iff_isUnit_det] at hu
  have real {k : Type} (h : Metric E k 𝕜) (hv : star v = v) : (h.gram v)ᴴ = (h.gram v)ᵀ :=
    (h.posDef v).isHermitian.eq.trans (h.isSymm hv).eq.symm
  refine ⟨(h.gram v)⁻¹ *ᵥ (B.map v)ᴴ *ᵥ (h.pushForward B hB).gram v *ᵥ u, ?_, fun z hz => ?_, fun hv hu => ?_⟩
  · rw [mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, gram_pushForward, mul_nonsing_inv _ hu, one_mulVec]
  · rw [form_eq, star_mulVec, star_mulVec, (h.posDef v).inv.isHermitian.eq, conjTranspose_conjTranspose,
      ← dotProduct_mulVec, ← dotProduct_mulVec, mulVec_mulVec z, nonsing_inv_mul _ (h.posDef v).det_pos.ne'.isUnit,
      one_mulVec, hz, dotProduct_zero]
  · refine Matrix.star_mulVec_eq ?_ (Matrix.star_mulVec_eq ?_ (Matrix.star_mulVec_eq (real _ hv) hu))
    · rw [conjTranspose_nonsing_inv, transpose_nonsing_inv, real _ hv]
    · rw [conjTranspose_conjTranspose, conjTranspose_map_place hv, transpose_transpose]

/-- The projection keeps the inner products of the vectors orthogonal to the kernel. -/
theorem form_pushForward {x : ι → 𝕜} (hx : ∀ z, B.map v *ᵥ z = 0 → h.form v z x = 0) (y : ι → 𝕜) :
    (h.pushForward B hB).form v (B.map v *ᵥ y) (B.map v *ᵥ x) = h.form v y x := by
  obtain ⟨S, lifts, left, -⟩ := Matrix.exists_orthogonal_lift (h.posDef v) (h.posDef_pushForward_inv hB v)
  have orth := hx (y - S *ᵥ B.map v *ᵥ y) (by rw [mulVec_sub, mulVec_mulVec _ _ S, lifts, one_mulVec, sub_self])
  rw [form_eq, mulVec_sub, dotProduct_sub, sub_eq_zero, mulVec_mulVec _ _ S, left, ← mulVec_mulVec _ _ᴴ,
    dotProduct_mulVec _ _ᴴ, ← star_mulVec, ← h.gram_pushForward hB] at orth
  exact orth.symm

variable (v)

/-- The quotient norm of `B x` is the norm of the projection `x'` of `x` orthogonally to `ker B`. -/
theorem exists_proj_pushForward (x : ι → 𝕜) :
    ∃ x', B.map v *ᵥ x' = B.map v *ᵥ x ∧
      (∀ z, B.map v *ᵥ z = 0 → h.form v z x' = 0) ∧
      (h.pushForward B hB).squaredNormOver v (B.map v *ᵥ x) = h.squaredNormOver v x' :=
  have ⟨x', same, orth, _⟩ := h.exists_lift (v := v) hB (B.map v *ᵥ x)
  ⟨x', same, orth, same ▸ congrArg RCLike.re (h.form_pushForward hB orth x')⟩

/-- The projection has norm at most one. -/
theorem normOver_pushForward_le (x : ι → 𝕜) : (h.pushForward B hB).normOver v (B.map v *ᵥ x) ≤ h.normOver v x := by
  obtain ⟨y, same, orth, sq_eq⟩ := h.exists_proj_pushForward hB v x
  obtain ⟨e, he, hn⟩ := h.exists_isometry v
  have orth_diff := orth (x - y) (by rw [mulVec_sub, same, sub_self])
  rw [normOver, sq_eq, ← normOver, hn, hn, ← add_sub_cancel y x, map_add,
    ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (he _ _ ▸ orth_diff)]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

omit hB
variable {v}

/-- The quotient of a subspace `range A ⊇ ker B` by `ker B` has the metric of a subspace of the quotient. -/
theorem form_pushForward_pullBack [Fintype σ] [Fintype τ] [DecidableEq σ] [DecidableEq τ] {A : Matrix ι κ E}
    (hA : Function.Injective A.mulVec) {B : Matrix σ ι E} (hB : Function.Surjective B.mulVec) {B' : Matrix τ κ E}
    (hB' : Function.Surjective B'.mulVec) (h1 : LinearMap.ker B.mulVecLin ≤ LinearMap.range A.mulVecLin)
    (h2 : LinearMap.ker (B * A).mulVecLin = LinearMap.ker B'.mulVecLin) (x y : κ → 𝕜) :
    ((h.pullBack A hA).pushForward B' hB').form v (B'.map v *ᵥ x) (B'.map v *ᵥ y) =
      (h.pushForward B hB).form v ((B * A).map v *ᵥ x) ((B * A).map v *ᵥ y) := by
  obtain ⟨C, hC⟩ := Matrix.exists_mul_eq_of_ker_le h2.le
  obtain ⟨D, hD⟩ := Matrix.exists_mul_eq_of_ker_le h2.ge
  obtain ⟨z, e, hz, -⟩ := (h.pullBack A hA).exists_lift (v := v) hB' (B'.map v *ᵥ y)
  have same : (B * A).map v *ᵥ y = (B * A).map v *ᵥ z := by
    rw [← hD, map_mul_mulVec, map_mul_mulVec, e]
  rw [← e, same, form_pushForward _ hB' hz, map_mul_mulVec, map_mul_mulVec, form_pullBack,
    h.form_pushForward hB fun w hw => ?_]
  obtain ⟨k, rfl⟩ := Matrix.exists_eq_map_mulVec h1 hw
  rw [← h.form_pullBack A hA, hz k (by rw [← hC, map_mul_mulVec, map_mul_mulVec, hw, mulVec_zero])]

end QL.Metric
