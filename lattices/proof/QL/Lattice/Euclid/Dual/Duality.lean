/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Dual.Basic
public import QL.Lattice.Euclid.Sub.Quot

/-! # Duality exchanges sublattices and quotients

The annihilator `ann L M` and the hyperplane section `hyper L y`. -/

public section

namespace QL.Euclid

open Submodule InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {L M N : Submodule ℤ F} {x y : F}

theorem mem_hyper : x ∈ hyper L y ↔ x ∈ L ∧ ⟪y, x⟫_ℝ = 0 := and_congr_right' mem_orthogonal_singleton_iff_inner_right

theorem isSat_hyper (L : Submodule ℤ F) (y : F) : IsSaturated (hyper L y) L := isSaturated_inf _ _

theorem isSat_ann (L M : Submodule ℤ F) : IsSaturated (ann L M) (dual L) := isSaturated_inf _ _

theorem ann_anti (h : M ≤ N) : ann L N ≤ ann L M := fun _ hx => ⟨hx.1, orthogonal_le (span_mono h) hx.2⟩

variable [FiniteDimensional ℝ F]

/-- For `M ≤ L`, the dual of `quotientLattice M L` is the part of `dual L` that is orthogonal to `M`. -/
theorem dual_along (hle : M ≤ L) : dual (quotientLattice M L) = ann L M := by
  ext x
  rw [mem_dual, sp_along M L hle]
  constructor
  · rintro ⟨⟨mem, orth⟩, integral⟩
    exact ⟨mem_dual.2 ⟨mem, fun y hy => inner_starProjection_of_mem orth y ▸ integral _ ⟨y, hy, rfl⟩⟩, orth⟩
  · rintro ⟨hx, orth⟩
    obtain ⟨mem, integral⟩ := mem_dual.1 hx
    refine ⟨⟨mem, orth⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (inner_starProjection_of_mem orth y).symm ▸ integral y hy

/-- `(M^⊥)^⊥ = M` for a primitive `M`. -/
theorem _root_.QL.IsSaturated.ann_ann (hs : IsSaturated M L) (h : IsDiscreteLattice L) :
    ann (dual L) (ann L M) = M := by
  rw [ann, h.dual_dual, ← dual_along hs.le, (hs.isLat_along h).linearSpan_dual, sp_along _ _ hs.le]
  refine le_antisymm (fun x hx => hs.mem x hx.1 ?_) fun x hx => ⟨hs.le hx, fun y hy => ?_⟩
  · have hm : (linearSpan M)ᗮ.starProjection x ∈ linearSpan L ⊓ (linearSpan M)ᗮ :=
      (sp_along _ _ hs.le).le (Submodule.subset_span ⟨x, hx.1, rfl⟩)
    have e := hx.2 _ hm
    rw [← Submodule.inner_starProjection_of_mem hm.2, inner_self_eq_zero] at e
    exact projAlong_eq_zero_iff.1 e
  · exact Submodule.inner_left_of_mem_orthogonal (Submodule.subset_span hx) hy.2

/-- In a lattice `L = dual L` the part orthogonal to a primitive `M` has the determinant of `M`. -/
theorem _root_.QL.IsSaturated.covol_inf_orthogonal (hs : IsSaturated M L) (h : IsDiscreteLattice L) (hd : dual L = L) :
    covolume (L ⊓ (linearSpan M)ᗮ.restrictScalars ℤ) = covolume M := by
  have product := (hs.isLat_along h).covol_dual
  rw [dual_along hs.le, ann, hd] at product
  exact mul_right_cancel₀ (hs.isLat_along h).covol_pos.ne'
    (product.trans ((h.covol_eq_one hd).symm.trans (hs.covol_eq_mul h)))

theorem _root_.QL.IsSaturated.along_ann (hM : IsSaturated M L) (h : IsDiscreteLattice L) :
    quotientLattice (ann L M) (dual L) = dual M := by
  rw [← ((isSat_ann L M).isLat_along h.isLat_dual).dual_dual, dual_along (isSat_ann L M).le, hM.ann_ann h]

theorem preim_hyper (hy : y ∈ dual (quotientLattice M L)) : preim M L (hyper (quotientLattice M L) y) = hyper L y := by
  have orth : y ∈ (linearSpan M)ᗮ := (span_le.2 fun _ ⟨w, _, e⟩ => e ▸ starProjection_apply_mem _ w :
    linearSpan (quotientLattice M L) ≤ (linearSpan M)ᗮ) hy.1
  have e (x : F) : ⟪y, projAlong M x⟫_ℝ = ⟪y, x⟫_ℝ := Submodule.inner_starProjection_of_mem orth x
  ext x
  rw [mem_preim, mem_hyper, mem_hyper, e]
  exact and_congr_right fun hx => and_iff_right ⟨x, hx, rfl⟩

namespace IsPrim

variable (hy : IsPrim (dual L) y) (h : IsDiscreteLattice L)
include hy h

theorem dual_along_hyper : dual (quotientLattice (hyper L y) L) = ℤ ∙ y := by
  have := hy.2.ann_ann h.isLat_dual
  rwa [h.dual_dual, ann.eq_def (dual L), h.dual_dual, linearSpan_span_singleton, ← dual_along inf_le_left] at this

/-- A primitive vector of the dual takes the value 1 on the lattice. -/
theorem exists_inner_eq_one : ∃ x ∈ L, ⟪y, x⟫_ℝ = 1 := by
  have one : ⟪y, (‖y‖ ^ 2)⁻¹ • y⟫_ℝ = 1 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hy.1))]
  have in_dual : (‖y‖ ^ 2)⁻¹ • y ∈ dual (ℤ ∙ y) := dual_span_singleton hy.1 ▸ mem_span_singleton_self _
  rw [← hy.2.along_ann h.isLat_dual, h.dual_dual] at in_dual
  obtain ⟨x, hx, image⟩ := mem_along.1 in_dual
  have orth : linearSpan (ann (dual L) (ℤ ∙ y)) ≤ (linearSpan (ℤ ∙ y))ᗮ := span_le.2 fun _ hu => hu.2
  have zero := inner_right_of_mem_orthogonal (subset_span (mem_span_singleton_self y)) (orth (sub_projAlong_mem _ x))
  exact ⟨x, hx, by rwa [inner_sub_right, image, one, sub_eq_zero] at zero⟩

end IsPrim

end QL.Euclid
