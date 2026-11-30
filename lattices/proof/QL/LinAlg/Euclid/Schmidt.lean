/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Euclid.ProjAlong
public import QL.LinAlg.Form.Schmidt
import QL.LinAlg.Euclid.Norm
import QL.LinAlg.Span.Basic
import QL.LinAlg.Span.Triangular

/-! # Gram-Schmidt vectors of a family with any ordered index type; no linear independence is assumed -/

public section

namespace QL.Euclid

open InnerProductSpace Submodule

variable {ι κ F F' : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι] [LinearOrder κ]
  [LocallyFiniteOrderBot κ] [WellFoundedLT κ] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup F']
  [InnerProductSpace ℝ F'] {b : ι → F} {c : κ → F} {i : ι} {j : κ} {x y : F} {s : Finset ι} {S : Set ι}

theorem _root_.QL.isGramSchmidt_innerₗ (b : ι → F) :
    IsGramSchmidt (innerₗ F) b (gramSchmidt ℝ b) := fun i => by
  refine .of_span ?_ (Set.forall_mem_image.2 fun _ h => inner_eq_zero_symm.1 (gramSchmidt_inv_triangular ℝ b h))
  rw [gramSchmidt_def, sub_sub_cancel, ← span_gramSchmidt_Iio]
  exact sum_mem fun m hm =>
    span_mono (by simpa using ⟨m, Finset.mem_Iio.1 hm, rfl⟩) (starProjection_apply_mem _ _)

theorem _root_.QL.gramSchmidt_innerₗ (v : ι → F) (i : ι) :
    LinearMap.BilinForm.gramSchmidt (innerₗ F) v i = gramSchmidt ℝ v i :=
  (LinearMap.BilinForm.isGramSchmidt_gramSchmidt isAnisotropic_innerₗ v i).unique isAnisotropic_innerₗ
    (isGramSchmidt_innerₗ v i)

/-! ## `b̃_i` is the vector of `b_i + span(b_j, j < i)` that is orthogonal to this span -/

theorem gramSchmidtVector_mem_orthogonal (b : ι → F) (i) : gramSchmidt ℝ b i ∈ (span ℝ (b '' Set.Iio i))ᗮ :=
  (isGramSchmidt_innerₗ b i).orth

theorem inner_gramSchmidtVector_eq_zero (hy : y ∈ span ℝ (b '' Set.Iio i)) : ⟪gramSchmidt ℝ b i, y⟫_ℝ = 0 :=
  inner_left_of_mem_orthogonal hy (gramSchmidtVector_mem_orthogonal b i)

theorem gramSchmidtVector_eq_of (h : b i - x ∈ span ℝ (b '' Set.Iio i)) (h' : ∀ j < i, ⟪x, b j⟫_ℝ = 0) :
    gramSchmidt ℝ b i = x :=
  (isGramSchmidt_innerₗ b i).unique isAnisotropic_innerₗ
    (.of_span h (Set.forall_mem_image.2 fun j hj => inner_eq_zero_symm.1 (h' j hj)))

/-- If the predecessors span the same space `V` and `c_j ∈ r b_i + V`, then `c̃_j = r b̃_i`. -/
theorem gramSchmidtVector_eq_smul {r : ℝ} (same : span ℝ (c '' Set.Iio j) = span ℝ (b '' Set.Iio i))
    (h : c j - r • b i ∈ span ℝ (b '' Set.Iio i)) : gramSchmidt ℝ c j = r • gramSchmidt ℝ b i :=
  (isGramSchmidt_innerₗ b).eq_smul isAnisotropic_innerₗ (isGramSchmidt_innerₗ c) same h

theorem gramSchmidtVector_congr (same : span ℝ (c '' Set.Iio j) = span ℝ (b '' Set.Iio i))
    (h : c j - b i ∈ span ℝ (b '' Set.Iio i)) : gramSchmidt ℝ c j = gramSchmidt ℝ b i := by
  simpa using gramSchmidtVector_eq_smul (r := 1) same (by simpa using h)

/-- An initial part of a family. -/
theorem gramSchmidtVector_comp (b : ι → F) {e : κ → ι} (he : e '' Set.Iio j = Set.Iio (e j)) :
    gramSchmidt ℝ (b ∘ e) j = gramSchmidt ℝ b (e j) :=
  gramSchmidtVector_congr (by rw [Set.image_comp, he]) (by simp)

/-- Each vector of the family is multiplied by a number of its own. -/
theorem gramSchmidtVector_rescale {c : ι → ℝ} (hc : ∀ j, c j ≠ 0) (b : ι → F) (i) :
    gramSchmidt ℝ (fun j => c j • b j) i = c i • gramSchmidt ℝ b i :=
  gramSchmidtVector_eq_smul (span_image_smul (fun j _ => hc j) fun _ _ => rfl) (by simp)

theorem gramSchmidtVector_mem_span (b : ι → F) (i) : gramSchmidt ℝ b i ∈ span ℝ (Set.range b) :=
  span_mono (Set.image_subset_range _ _) (gramSchmidt_mem_span ℝ b le_rfl)

theorem inner_gramSchmidtVector_self (b : ι → F) (i) :
    ⟪gramSchmidt ℝ b i, b i⟫_ℝ = ‖gramSchmidt ℝ b i‖ ^ 2 :=
  (real_inner_comm ..).trans ((isGramSchmidt_innerₗ b i).apply_self.trans (real_inner_self_eq_norm_sq _))

theorem norm_gramSchmidtVector_le_sub (hy : y ∈ span ℝ (b '' Set.Iio i)) : ‖gramSchmidt ℝ b i‖ ≤ ‖b i - y‖ := by
  simpa only [real_inner_self_eq_norm_sq, sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)] using
    show ⟪_, _⟫_ℝ ≤ ⟪_, _⟫_ℝ from (isGramSchmidt_innerₗ b i).le isInner_innerₗ hy

theorem norm_gramSchmidtVector_le (b : ι → F) (i) : ‖gramSchmidt ℝ b i‖ ≤ ‖b i‖ := by
  simpa using norm_gramSchmidtVector_le_sub (b := b) (i := i) (zero_mem _)

/-- P02 Fact 2.1 (f); P03 Fact 1.1 (e): linear maps and Gram-Schmidt norms. -/
theorem norm_gramSchmidtVector_map_le {A : F →ₗ[ℝ] F'} {μ : ℝ} (hA : ∀ x ∈ span ℝ (Set.range b), ‖A x‖ ≤ μ * ‖x‖) (i) :
    ‖gramSchmidt ℝ (A ∘ b) i‖ ≤ μ * ‖gramSchmidt ℝ b i‖ := by
  refine le_trans ?_ (hA _ (gramSchmidtVector_mem_span b i))
  have := norm_gramSchmidtVector_le_sub (b := A ∘ b) (i := i) (y := A (b i - gramSchmidt ℝ b i)) (by
    rw [Set.image_comp, ← map_span]; exact mem_map_of_mem (isGramSchmidt_innerₗ b i).sub_mem)
  simpa using this

/-! ## Coordinates along the Gram-Schmidt vectors -/

theorem inner_sum_gramSchmidtVector (b : ι → F) (x : ι → ℝ) (hi : i ∈ s) :
    ⟪gramSchmidt ℝ b i, ∑ j ∈ s, x j • gramSchmidt ℝ b j⟫_ℝ = x i * ‖gramSchmidt ℝ b i‖ ^ 2 :=
  real_inner_self_eq_norm_sq (F := F) _ ▸ (isGramSchmidt_innerₗ b).apply_sum isInner_innerₗ.symm x hi

theorem norm_sq_sum_gramSchmidtVector (b : ι → F) (x : ι → ℝ) (s : Finset ι) :
    ‖∑ j ∈ s, x j • gramSchmidt ℝ b j‖ ^ 2 = ∑ j ∈ s, x j ^ 2 * ‖gramSchmidt ℝ b j‖ ^ 2 := by
  simpa only [← real_inner_self_eq_norm_sq] using! (isGramSchmidt_innerₗ b).self_sum isInner_innerₗ.symm x s

theorem eq_sum_gramSchmidtVector_of_mem (hs : IsLowerSet (s : Set ι)) (hx : x ∈ span ℝ (b '' s)) :
    x = ∑ i ∈ s, (⟪gramSchmidt ℝ b i, x⟫_ℝ / ‖gramSchmidt ℝ b i‖ ^ 2) • gramSchmidt ℝ b i := by
  simpa only [← real_inner_self_eq_norm_sq] using! (isGramSchmidt_innerₗ b).eq_sum isAnisotropic_innerₗ hs hx

theorem eq_sum_gramSchmidtVector [Fintype ι] {v : F} (hv : v ∈ span ℝ (Set.range b)) :
    v = ∑ i, (⟪gramSchmidt ℝ b i, v⟫_ℝ / ‖gramSchmidt ℝ b i‖ ^ 2) • gramSchmidt ℝ b i :=
  eq_sum_gramSchmidtVector_of_mem (by simp [isLowerSet_univ]) (by simpa using hv)

/-- A family that is unitriangular in pairwise orthogonal vectors has these as Gram-Schmidt vectors. -/
theorem gramSchmidtVector_eq_of_triangular {g : ι → F} (hS : IsLowerSet S) (orth : ∀ i ∈ S, ∀ j < i, ⟪g j, g i⟫_ℝ = 0)
    (tri : ∀ i ∈ S, b i - g i ∈ span ℝ (g '' Set.Iio i)) (hi : i ∈ S) : gramSchmidt ℝ b i = g i :=
  (isGramSchmidt_innerₗ b).eq_of_triangular isAnisotropic_innerₗ hS orth tri hi

omit [LocallyFiniteOrderBot ι] [WellFoundedLT ι] in
private theorem exists_last (hx : x ∈ span ℤ (b '' S)) (h0 : x ≠ 0) :
    ∃ j ∈ S, ∃ z : ℤ, z ≠ 0 ∧ x - (z : ℝ) • b j ∈ span ℝ (b '' Set.Iio j) ∧ x ∈ span ℝ (b '' Set.Iic j) := by
  obtain ⟨j, hj, z, hz, mem⟩ := exists_last_coeff hx h0
  replace mem : x - (z : ℝ) • b j ∈ span ℝ (b '' Set.Iio j) :=
    Int.cast_smul_eq_zsmul ℝ z (b j) ▸ span_subset_span ℤ ℝ _ mem
  refine ⟨j, hj, z, hz, mem, ?_⟩
  rw [← Set.Iio_insert, Set.image_insert_eq]
  exact mem_span_insert.2 ⟨z, _, mem, (add_sub_cancel ..).symm⟩

/-- The last nonzero coefficient of a lattice vector is a Gram-Schmidt coordinate. -/
theorem exists_inner_gramSchmidtVector_eq_int (hx : x ∈ span ℤ (b '' S)) (h0 : x ≠ 0) :
    ∃ j ∈ S, ∃ z : ℤ, z ≠ 0 ∧ ⟪gramSchmidt ℝ b j, x⟫_ℝ = z * ‖gramSchmidt ℝ b j‖ ^ 2 ∧
      x ∈ span ℝ (b '' Set.Iic j) := by
  obtain ⟨j, hj, z, hz, mem, mem'⟩ := exists_last hx h0
  refine ⟨j, hj, z, hz, ?_, mem'⟩
  rw [real_inner_comm, ← real_inner_self_eq_norm_sq]
  exact (isGramSchmidt_innerₗ b).apply_of_sub_mem mem

/-- A nonzero vector of a lattice is at least as long as the Gram-Schmidt vector at its last nonzero coefficient. -/
theorem exists_gramSchmidtVector_le_norm_of_ne_zero (hx : x ∈ span ℤ (b '' S)) (h0 : x ≠ 0) :
    ∃ j ∈ S, ‖gramSchmidt ℝ b j‖ ≤ ‖x‖ ∧ x ∈ span ℝ (b '' Set.Iic j) := by
  obtain ⟨j, hj, z, hz, mem, mem'⟩ := exists_last hx h0
  refine ⟨j, hj, le_of_sq_le_sq ?_ (norm_nonneg _), mem'⟩
  simpa only [← real_inner_self_eq_norm_sq] using! (isGramSchmidt_innerₗ b).le_of_sub_zsmul_mem isInner_innerₗ hz mem

/-! ## The vector `y` in the span of `b_1, …, b_i` with `⟨b_j, y⟩ = 0` for `j < i` and `⟨b_i, y⟩ = 1` -/

section
variable (mem : y ∈ span ℝ (b '' Set.Iic i)) (orth : ∀ j < i, ⟪b j, y⟫_ℝ = 0) (one : ⟪b i, y⟫_ℝ = 1)
include mem orth one

theorem eq_inv_smul_gramSchmidtVector : y = (‖gramSchmidt ℝ b i‖ ^ 2)⁻¹ • gramSchmidt ℝ b i := by
  obtain ⟨a, inv, rfl⟩ := (isGramSchmidt_innerₗ b).exists_eq_smul_of_dual isAnisotropic_innerₗ mem orth one
  rw [← real_inner_self_eq_norm_sq]
  exact congrArg (· • _) (eq_inv_of_mul_eq_one_left inv)

end

/-! ## Projections -/

variable [FiniteDimensional ℝ F]

/-- `b̃_i` is the component of `b_i` orthogonal to `b_1, …, b_(i-1)`. -/
theorem gramSchmidtVector_eq_projAlong (b : ι → F) (i) : gramSchmidt ℝ b i = projAlong (b '' Set.Iio i) (b i) :=
  (isGramSchmidt_innerₗ b i).unique isAnisotropic_innerₗ (isResidual_projAlong ..)

/-- The Gram-Schmidt vectors of a family that is projected along a set. -/
theorem gramSchmidtVector_projAlong_comp (T : Set F) (b : ι → F) (i) :
    gramSchmidt ℝ (projAlong T ∘ b) i = projAlong (T ∪ b '' Set.Iio i) (b i) := by
  rw [gramSchmidtVector_eq_projAlong, projAlong_union_eq_image, Set.image_comp, Function.comp_apply]

end QL.Euclid
