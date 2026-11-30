/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Constructions
import QL.Lattice.Hermitian.Metric.Quotient
import QL.NumberField.Place.Span

/-! # A quotient at a place is the orthogonal complement (P01 Definition 10.3 (b)) -/

public section

namespace QL.HermitianLattice

open NumberField Matrix

variable {E 𝕜 : Type} [Field E] [RCLike 𝕜] {ι : Type} [Fintype ι] (M : HermitianLattice E ι 𝕜) {v : Place E 𝕜}

/-- The orthogonal complement of `W_v` in `M_v`. -/
@[expose] noncomputable def orth (W : M.Saturated) (v : Place E 𝕜) : Set (ι → 𝕜) :=
  {x | x ∈ realSpan M.carrierModule v ∧ ∀ w ∈ realSpan W.1 v, M.metric.form v w x = 0}

private theorem form_eq_zero_of_mem_orth [DecidableEq ι] {W : M.Saturated} {x : ι → 𝕜} (hx : x ∈ M.orth W v) (z : ι → 𝕜)
    (hz : (quotientMatrix W.span).map v *ᵥ z = 0) : M.metric.form v z x = 0 := by
  replace hz := (mem_spanAt_iff (ker_quotientMatrix W.span)).2 hz
  induction hz using Submodule.span_induction with
  | mem _ h => exact hx.2 _ (Submodule.subset_span h)
  | zero => simp [Metric.form_eq]
  | add _ _ _ _ h₁ h₂ => exact (map_add ..).trans ((congrArg₂ _ h₁ h₂).trans (add_zero 0))
  | smul _ _ _ h₁ => rw [Metric.form_smul_left, h₁, mul_zero]

/-- P01 Definition 10.3 (b): the projection keeps the inner products of the orthogonal complement of `W_v` in `M_v` … -/
theorem form_quotient [DecidableEq ι] (W : M.Saturated) {x y : ι → 𝕜} (hy : y ∈ M.orth W v) :
    (M.quotient W).metric.form v
    ((quotientMatrix W.span).map v *ᵥ x) ((quotientMatrix W.span).map v *ᵥ y) = M.metric.form v x y :=
  M.metric.form_pushForward (quotientMatrix_surjective _) (M.form_eq_zero_of_mem_orth hy) x

/-- P01 Definition 10.3 (b): … and maps it bijectively onto `(M / W)_v`. -/
theorem bijOn_orth [NumberField E] [DecidableEq ι] (W : M.Saturated) (v : Place E 𝕜) :
    Set.BijOn ((quotientMatrix W.span).map v).mulVec (M.orth W v) (realSpan (M.quotient W).carrierModule v) := by
  have image : realSpan (M.quotient W).carrierModule v = _ := realSpan_imageUnder
    (quotientMatrix W.span) M.carrierModule v
  refine ⟨fun x hx => image.ge ⟨x, hx.1, rfl⟩, fun x hx y hy h => sub_eq_zero.1 (by_contra fun h0 => ?_),
    fun u hu => ?_⟩
  · have killed : (quotientMatrix W.span).map v *ᵥ (x - y) = 0 := by rw [mulVec_sub, h, sub_self]
    refine (M.metric.squaredNormOver_pos v h0).ne' ((congrArg RCLike.re (?_ : _ = (0 : 𝕜))).trans (map_zero _))
    conv_lhs => rw [Metric.form_eq, star_sub, sub_dotProduct]
    exact sub_eq_zero.2 ((M.form_eq_zero_of_mem_orth hx _ killed).trans (M.form_eq_zero_of_mem_orth hy _ killed).symm)
  · obtain ⟨x, hx, orth, real⟩ := M.metric.exists_lift (v := v) (quotientMatrix_surjective W.span) u
    obtain ⟨y, hy, h⟩ := image.le hu
    have diff_mem : x - y ∈ spanAt W.1 v :=
      (mem_spanAt_iff (ker_quotientMatrix W.span)).2 (by rw [mulVec_sub, hx, ← h]; simp)
    exact ⟨x, ⟨mem_realSpan.2 ⟨by simpa using add_mem (spanAt_mono W.2.le v diff_mem) (mem_realSpan.1 hy).1,
      fun hv => real hv ((mem_realSpan.1 hu).2 hv)⟩,
      fun w hw => orth w ((mem_spanAt_iff (ker_quotientMatrix W.span)).1 (mem_realSpan.1 hw).1)⟩, hx⟩

end QL.HermitianLattice
