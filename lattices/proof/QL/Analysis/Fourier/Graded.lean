/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space

/-! # The components of fixed degree for a graded Hilbert basis -/

public section

namespace HilbertBasis

open Submodule
open scoped InnerProductSpace

variable {E κ : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (e : HilbertBasis κ ℝ E) (d : κ → ℕ)

/-- The span of the basis vectors of degree `l`. -/
abbrev part (l : ℕ) : Submodule ℝ E := span ℝ (e '' {i | d i = l})

theorem isOrtho_part : Pairwise fun l l' => part e d l ⟂ part e d l' := fun _ _ h =>
  isOrtho_span.2 <| by
    rintro _ ⟨i, rfl, rfl⟩ _ ⟨j, rfl, rfl⟩
    exact e.orthonormal.inner_eq_zero fun e => h (congrArg d e)

/-- If the coefficients of `g` are those of `f` times `w_l` in degree `l`, then `g = ∑ w_l f^(l)`. -/
theorem hasSum_part [CompleteSpace E] [∀ l, (part e d l).HasOrthogonalProjection] {f g : E} {w : ℕ → ℝ}
    (h : ∀ i, ⟪e i, g⟫_ℝ = w (d i) * ⟪e i, f⟫_ℝ) : HasSum (fun l => w l • (part e d l).starProjection f) g := by
  refine ((Equiv.sigmaFiberEquiv d).hasSum_iff.2 (e.hasSum_repr g)).sigma fun l => ?_
  have := (((e.hasSum_repr f).mapL (part e d l).starProjection).const_smul (w l))
  refine ((hasSum_subtype_iff_of_support_subset (s := {i | d i = l}) fun i hi => by_contra fun hl => hi ?_).2
    this).congr_fun ?_
  · rw [map_smul, (starProjection_apply_eq_zero_iff _).2, smul_zero, smul_zero]
    exact isOrtho_part e d hl (subset_span ⟨i, rfl, rfl⟩)
  · rintro ⟨i, rfl⟩
    simp [e.repr_apply_apply, h, mul_smul, starProjection_eq_self_iff.2 (subset_span ⟨i, rfl, rfl⟩ : e i ∈ part e d _)]

/-- Parseval's identity for the components. -/
theorem hasSum_norm_sq_part [CompleteSpace E] [∀ l, (part e d l).HasOrthogonalProjection] (f : E) :
    HasSum (fun l => ‖(part e d l).starProjection f‖ ^ 2) (‖f‖ ^ 2) := by
  have := (hasSum_part e d (w := 1) (f := f) (g := f) (by simp)).mapL (innerSL ℝ f)
  rw [innerSL_apply_apply, real_inner_self_eq_norm_sq] at this
  exact this.congr_fun fun l => by
    simpa [real_inner_comm] using (re_inner_starProjection_eq_normSq (part e d l) f).symm

end HilbertBasis
