/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Dual
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import QL.LinAlg.Euclid.Projection

/-! # The inner product as a form; Gram matrices -/

public section

namespace QL

open Matrix
open scoped InnerProductSpace

variable {F ι : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem gramOn_innerₗ (v : ι → F) : gramOn (innerₗ F) v = gram ℝ v := rfl

theorem isInner_innerₗ : IsInner (innerₗ F) := ⟨fun _ _ => real_inner_comm .., fun _ => real_inner_self_pos.2⟩

theorem isAnisotropic_innerₗ : IsAnisotropic (innerₗ F) := isInner_innerₗ.isAnisotropic

theorem proj_innerₗ [FiniteDimensional ℝ F] (U : Submodule ℝ F) (x : F) :
    LinearMap.BilinForm.proj (innerₗ F) U x = U.starProjection x :=
  isAnisotropic_innerₗ.proj_eq_iff.2 ⟨U.starProjection_apply_mem x, fun y hy => by
    simp [Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hy]⟩

variable [Fintype ι] (v : ι → F)

theorem quad_gram (x : ι → ℝ) : quad (gram ℝ v) x = ‖∑ i, x i • v i‖ ^ 2 :=
  (quad_gramOn (innerₗ F) v x).trans (real_inner_self_eq_norm_sq _)

namespace Euclid

variable [DecidableEq ι] [FiniteDimensional ℝ F] {v} (hv : LinearIndependent ℝ v) (x : F)
include hv

/-- The orthogonal projection onto the span of independent vectors, from their Gram matrix: `B (Bᵀ B)⁻¹ Bᵀ = π_V` (P02,
proof of Lemma 4.2). -/
theorem starProjection_span_range :
    (Submodule.span ℝ (Set.range v)).starProjection x =
      ∑ i, ((gram ℝ v)⁻¹ *ᵥ dualCoords (innerₗ F) v x) i • v i :=
  (proj_innerₗ ..).symm.trans (isAnisotropic_innerₗ.sum_coords hv x).symm

/-- `wᵀ G_S⁻¹ w = |Π_S x|²` for `w = (⟨x, v_i⟩)_i`. -/
theorem quad_gram_inv :
    quad (gram ℝ v)⁻¹ (dualCoords (innerₗ F) v x) = ‖(Submodule.span ℝ (Set.range v)).starProjection x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Submodule.inner_starProjection_of_mem (Submodule.starProjection_apply_mem _ x),
    starProjection_span_range hv, quad_apply, dotProduct_comm]
  exact (apply_sum_smul (innerₗ F) ..).symm

end Euclid

end QL
