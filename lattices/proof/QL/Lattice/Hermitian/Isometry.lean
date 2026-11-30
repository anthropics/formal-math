/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Degree.Transport
public import QL.Lattice.Hermitian.Dual
import QL.Lattice.Hermitian.Metric.Density
import QL.Lattice.Hermitian.Metric.Quotient

/-! # Isometries of lattices -/

public section

namespace QL.HermitianLattice

open NumberField Matrix
open scoped ComplexOrder

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] [AllPlaces E 𝕜] {ι κ σ : Type} [Fintype ι] [Fintype κ]
  {v : Place E 𝕜} {M : HermitianLattice E ι 𝕜} {M' : HermitianLattice E κ 𝕜} {M'' : HermitianLattice E σ 𝕜}
  {A : Matrix κ ι E}

omit [NumberField E] [AllPlaces E 𝕜] in
theorem Isometric.trans [Fintype σ] (h : M.Isometric M') (h' : M'.Isometric M'') : M.Isometric M'' := by
  obtain ⟨A, h⟩ := h
  obtain ⟨B, h'⟩ := h'
  exact ⟨B * A, by rw [← imageUnder_imageUnder, h.1, h'.1], fun v x hx => by
    rw [← mulVec_mulVec, h'.2 v (A *ᵥ x) (h.1.le ⟨x, hx, rfl⟩), h.2 v x hx]⟩

theorem Isometric.deg_eq (h : M.Isometric M') : M'.deg = M.deg := by
  obtain ⟨A, h⟩ := h
  exact (congrArg _ h.1.symm).trans (M.metric.deg_imageUnder_of_isometry M.finitelyGenerated _ h.2)

omit [AllPlaces E 𝕜] in
/-- An isometry keeps the forms `h_v` on `M ⊗ 𝕜`. -/
theorem IsIsometryOnto.form_eq (h : M.IsIsometryOnto A M') {x y : ι → 𝕜} (hx : x ∈ M.fiber v) (hy : y ∈ M.fiber v) :
    M'.metric.form v (A.map v *ᵥ x) (A.map v *ᵥ y) = M.metric.form v x y := by
  let F := M.metric.gram v - (A.map v)ᴴ * M'.metric.gram v * A.map v
  have diff x y : star y ⬝ᵥ F *ᵥ x = M.metric.form v x y - M'.metric.form v (A.map v *ᵥ x) (A.map v *ᵥ y) := by
    simp only [F, Metric.form_eq, star_mulVec, ← mulVec_mulVec, ← dotProduct_mulVec, sub_mulVec, dotProduct_sub]
  have herm : F.IsHermitian :=
    (M.metric.posDef v).isHermitian.sub (isHermitian_conjTranspose_mul_mul _ (M'.metric.posDef v).isHermitian)
  have symm (hv : star v = v) : F.IsSymm := (M.metric.isSymm hv).sub (by
    rw [conjTranspose_map_place hv, IsSymm, transpose_mul, transpose_mul, transpose_transpose, M'.metric.isSymm hv,
      Matrix.mul_assoc])
  have zero_on_mod x (hx : x ∈ M.carrierModule) : RCLike.re (star (atPlace v x) ⬝ᵥ F *ᵥ atPlace v x) = 0 := by
    rw [diff, map_sub, ← atPlace_mulVec]
    exact sub_eq_zero.2 (h.2 v x hx).symm
  have zero_on_fiber x (hx : x ∈ M.fiber v) : star x ⬝ᵥ F *ᵥ x = 0 := by
    refine RCLike.ext (le_antisymm ?_ ?_) (by simpa using herm.im_star_dotProduct_mulVec_self x)
    · simpa [neg_mulVec] using
        nonneg_on_spanAt (fun hv => (symm hv).neg) (fun x hx => by simp [neg_mulVec, zero_on_mod x hx]) x hx
    · simpa using nonneg_on_spanAt symm (fun x hx => (zero_on_mod x hx).ge) x hx
  set a := star y ⬝ᵥ F *ᵥ x with ha
  have ha' : star x ⬝ᵥ F *ᵥ y = star a := by
    rw [star_dotProduct, star_mulVec, herm.eq, ← dotProduct_mulVec, ← ha]
  have polarization : star (x + a • y) ⬝ᵥ F *ᵥ (x + a • y) = 0 :=
    zero_on_fiber _ (add_mem hx (Submodule.smul_mem _ a hy))
  simp only [star_add, star_smul, mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, zero_on_fiber x hx, zero_on_fiber y hy, smul_eq_mul, ← ha, ha'] at polarization
  have norm_zero : star a * a = 0 := by linear_combination polarization / 2
  exact (sub_eq_zero.1 ((diff x y).symm.trans (by simpa using norm_zero))).symm

private theorem IsIsometryOnto.eq_zero (h : M.IsIsometryOnto A M') {x : ι → E} (hx : x ∈ M.span) (e : A *ᵥ x = 0) :
    x = 0 := Submodule.disjoint_def.1 (disjoint_span_ker (Metric.eq_zero_of_squaredNormAt_eq h.2)) x hx e

theorem Isometric.symm (h : M.Isometric M') : M'.Isometric M := by
  obtain ⟨A, h⟩ := h
  obtain ⟨D, hD, e⟩ := exists_mulVec_mulVec_eq (Metric.eq_zero_of_squaredNormAt_eq h.2)
  refine ⟨D, h.1 ▸ hD, fun v y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := h.1.ge hy
  exact (congrArg _ (e x hx)).trans (h.2 v x hx).symm

omit [AllPlaces E 𝕜] in
theorem isometric_coords (M : HermitianLattice E ι 𝕜) : M.coords.Isometric M := ⟨_, M.isIsometryOnto_coords⟩

/-- The transpose of an isometry is an isometry of the duals. -/
theorem IsIsometryOnto.dual [DecidableEq ι] [DecidableEq κ] [M.Full] [M'.Full] (h : M.IsIsometryOnto A M') :
    M'.dual.IsIsometryOnto Aᵀ M.dual := by
  have hA : Function.Injective A.mulVec :=
    (injective_iff_map_eq_zero A.mulVecLin).2 fun x => h.eq_zero (M.mem_span x)
  have surjective : Function.Surjective A.mulVec := fun y => by
    have mem : y ∈ Submodule.span E (M'.carrierModule : Set (κ → E)) := M'.mem_span y
    rw [← h.1, span_imageUnder] at mem
    exact mem.imp fun _ h => h.2
  obtain rfl : M = M'.pull A hA := HermitianLattice.ext
    ((Submodule.comap_map_eq_of_injective hA _).symm.trans (congrArg (preimageUnder A) h.1))
    (Metric.ext_form fun v x y => ((M'.metric.form_pullBack A hA v x y).trans
      (h.form_eq ((M.fiber_eq_top v).ge trivial) ((M.fiber_eq_top v).ge trivial))).symm)
  rw [dual_pull]
  refine ⟨rfl, fun v x _ => congrArg RCLike.re ?_⟩
  rw [atPlace_mulVec]
  refine Metric.form_pushForward _ (Matrix.surjective_transpose_mulVec hA) (fun z hz => ?_) _
  rw [injective_map_mulVec _ (injective_transpose_mulVec surjective) (hz.trans (mulVec_zero _).symm)]
  simp [Metric.form_eq]

/-- Isometric lattices have isometric duals. -/
theorem Isometric.dual_coords (h : M.Isometric M') : M.coords.dual.Isometric M'.coords.dual :=
  (M'.isometric_coords.trans (h.symm.trans M.isometric_coords.symm)).elim fun _ h => ⟨_, h.dual⟩

omit [AllPlaces E 𝕜] in
/-- Subquotients in other coordinates. -/
theorem isometric_subquotient_pull [DecidableEq ι] [DecidableEq κ] {A : Matrix ι κ E} (hA : Function.Injective A.mulVec)
    {a b : M.Saturated} {a' b' : (M.pull A hA).Saturated} (ha : a.1 = imageUnder A a'.1)
    (hb : b.1 = imageUnder A b'.1) :
    (M.subquotient a b).Isometric ((M.pull A hA).subquotient a' b') := by
  replace ha : a.span = a'.span.map A.mulVecLin := by rw [Sat.span, ha]; exact span_imageUnder ..
  have ker_eq : LinearMap.ker (quotientMatrix a.span * A).mulVecLin =
      LinearMap.ker (quotientMatrix a'.span).mulVecLin := by
    rw [mulVecLin_mul, LinearMap.ker_comp, ker_quotientMatrix, ker_quotientMatrix, ha]
    exact Submodule.comap_map_eq_of_injective hA _
  obtain ⟨C, hC⟩ := Matrix.exists_mul_eq_of_ker_le ker_eq.le
  refine ⟨C, ?_, ?_⟩
  · change imageUnder C (imageUnder _ b.1) = imageUnder _ b'.1
    rw [hb, ← hC, ← imageUnder_imageUnder, ← imageUnder_imageUnder]
  · rintro v _ ⟨_, hx, rfl⟩
    obtain ⟨x, -, rfl⟩ := hb.le hx
    have forms := M.metric.form_pushForward_pullBack (v := v) hA (quotientMatrix_surjective a.span)
      (quotientMatrix_surjective a'.span)
      ((ker_quotientMatrix _).trans_le (ha.trans_le LinearMap.map_le_range)) ker_eq (atPlace v x) (atPlace v x)
    rw [← atPlace_mulVec, ← atPlace_mulVec, ← mulVec_mulVec] at forms
    refine .trans (congrArg (Metric.squaredNormAt _ v) (?_ : _ = quotientMatrix a'.span *ᵥ x))
      (congrArg RCLike.re forms)
    rw [← hC, ← mulVec_mulVec, ← mulVec_mulVec]
    rfl

end QL.HermitianLattice
