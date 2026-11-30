/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic
public import QL.LinAlg.Euclid.Gram

/-! # The orthogonal projection `projAlong S` along the span of a set of vectors -/

public section

namespace QL.Euclid

open Matrix Submodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {S T : Set E} {u w : E}

theorem projAlong_congr (h : span ℝ S = span ℝ T) : projAlong S = projAlong T := by simp only [projAlong, h]

theorem projAlong_apply (S : Set E) (u : E) : projAlong S u = u - (span ℝ S).starProjection u :=
  starProjection_orthogonal_val u

theorem projAlong_mem_orthogonal (S : Set E) (u : E) : projAlong S u ∈ (span ℝ S)ᗮ := starProjection_apply_mem _ _

theorem sub_projAlong_mem (S : Set E) (u : E) : u - projAlong S u ∈ span ℝ S := by simp [projAlong_apply]

theorem inner_projAlong_eq_zero (hw : w ∈ span ℝ S) (u : E) : ⟪w, projAlong S u⟫_ℝ = 0 :=
  projAlong_mem_orthogonal S u w hw

theorem isResidual_projAlong (S : Set E) (u : E) : IsResidual (innerₗ E) (span ℝ S) u (projAlong S u) :=
  ⟨sub_projAlong_mem S u, projAlong_mem_orthogonal S u⟩

/-- The projection is the vector orthogonal to `S` that differs from `u` by an element of the span. -/
theorem projAlong_eq_of (h₁ : ∀ s ∈ S, ⟪s, w⟫_ℝ = 0) (h₂ : u - w ∈ span ℝ S) : projAlong S u = w :=
  (isResidual_projAlong S u).unique isAnisotropic_innerₗ (.of_span h₂ h₁)

theorem projAlong_eq_zero_iff : projAlong S u = 0 ↔ u ∈ span ℝ S :=
  (starProjection_apply_eq_zero_iff _).trans (by rw [orthogonal_orthogonal])

theorem projAlong_of_mem (h : u ∈ S) : projAlong S u = 0 := projAlong_eq_zero_iff.2 (subset_span h)

theorem projAlong_of_orth (h : ∀ s ∈ S, ⟪s, u⟫_ℝ = 0) : projAlong S u = u := projAlong_eq_of h (by simp)

theorem projAlong_eq_of_sub_mem (h : u - w ∈ span ℝ S) : projAlong S u = projAlong S w := by
  rwa [← projAlong_eq_zero_iff, map_sub, sub_eq_zero] at h

theorem projAlong_mem_iff {V : Submodule ℝ E} (h : S ⊆ V) : projAlong S u ∈ V ↔ u ∈ V := by
  rw [← V.add_mem_iff_right (span_le.2 h (sub_projAlong_mem S u)), sub_add_cancel]

theorem inner_projAlong_left (S : Set E) (u w : E) : ⟪projAlong S u, w⟫_ℝ = ⟪u, projAlong S w⟫_ℝ :=
  inner_starProjection_left_eq_right _ _ _

theorem projAlong_projAlong_of_le (h : span ℝ S ≤ span ℝ T) (u : E) : projAlong T (projAlong S u) = projAlong T u :=
  (projAlong_eq_of_sub_mem (h (sub_projAlong_mem S u))).symm

theorem norm_projAlong_le (S : Set E) (u : E) : ‖projAlong S u‖ ≤ ‖u‖ := norm_starProjection_apply_le _ _

theorem norm_projAlong_anti (h : span ℝ S ≤ span ℝ T) (u : E) : ‖projAlong T u‖ ≤ ‖projAlong S u‖ :=
  projAlong_projAlong_of_le h u ▸ norm_projAlong_le _ _

/-- To project along `S` and then along the projection of `T` is to project along `S ∪ T`. -/
theorem projAlong_union_eq_image (S T : Set E) (u : E) :
    projAlong (S ∪ T) u = projAlong (projAlong S '' T) (projAlong S u) := by
  have fixed : projAlong S (projAlong (S ∪ T) u) = projAlong (S ∪ T) u :=
    projAlong_of_orth fun s hs => inner_projAlong_eq_zero (subset_span (.inl hs)) u
  refine (projAlong_eq_of (Set.forall_mem_image.2 fun t ht => ?_) ?_).symm
  · rw [inner_projAlong_left, fixed, inner_projAlong_eq_zero (subset_span (.inr ht))]
  · obtain ⟨x, hx, y, hy, split⟩ := mem_sup.1 ((span_union S T).le (sub_projAlong_mem (S ∪ T) u))
    rw [← fixed, ← map_sub, ← split, map_add, projAlong_eq_zero_iff.2 hx, zero_add]
    exact apply_mem_span_image_of_mem_span _ hy

/-! ## Gram determinants -/

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The Gram determinant is that of the first block times that of the second, projected along the first. -/
theorem det_gram_sum (v : ι ⊕ κ → E) :
    (gram ℝ v).det = (gram ℝ (v ∘ .inl)).det * (gram ℝ fun j => projAlong (Set.range (v ∘ .inl)) (v (.inr j))).det :=
  det_gramOn_sum fun _ => isResidual_projAlong ..

end QL.Euclid
