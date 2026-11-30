/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Constructions
import QL.Lattice.Hermitian.Metric.Quotient
import QL.LinAlg.Euclid.ProjAlong
import QL.NumberField.Place.Span
import QL.LinAlg.Span.Basic

/-! # Saturated submodules and quotients of a lattice over `𝓞` in a Euclidean space -/

public section

namespace QL

open NumberField Module Matrix
open scoped InnerProductSpace

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] {ι : Type} [Fintype ι] {F : Type} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] {φ : (ι → E) →+ F} {W : Submodule (𝓞 E) (ι → E)}

theorem HermitianLattice.isSat_imageZ_iff [FiniteDimensional ℝ F] [AllPlaces E 𝕜]
    {M : HermitianLattice E ι 𝕜} (r : M.metric.Realizes φ) :
    QL.IsSaturated (imageZ φ W) (imageZ φ M.carrierModule) ↔ M.IsSaturated W := by
  constructor
  · intro h
    have le := r.imageZ_le_iff.1 h.le
    exact ⟨le, fun x hx hs =>
      r.apply_mem_imageZ.1 (h.mem _ ⟨x, hx, rfl⟩ ((r.apply_mem_linearSpan M.finitelyGenerated le hx).2 hs))⟩
  · intro h
    refine ⟨imageZ_mono h.le, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ hs
    exact ⟨x, h.mem x hx ((r.apply_mem_linearSpan M.finitelyGenerated h.le hx).1 hs), rfl⟩

theorem HermitianLattice.isSat_euclid [AllPlaces E 𝕜] (M : HermitianLattice E ι 𝕜) (W : M.Saturated) :
    QL.IsSaturated (M.metric.euclid W.1) M.euclid :=
  (isSat_imageZ_iff M.metric.realizes_emb).2 W.2

/-! ## Totally real fields -/

variable [IsTotallyReal E]

private theorem exists_extension (φ : (ι → E) →+ F) :
    ∃ Φ : (Place E → ι → ℝ) →ₗ[ℝ] F, ∀ x, Φ (fun v => atPlace v x) = φ x := by
  let b := Module.finBasis ℚ (ι → E)
  obtain ⟨Φ, hΦ⟩ := LinearIndependent.exists_comp_eq (linearIndependent_atPlaces (𝕜 := ℝ) b.linearIndependent) fun k =>
    φ (b k)
  refine ⟨Φ, fun x => ?_⟩
  have expand : (fun v => atPlace v x) = ∑ k, (b.repr x k : ℝ) • fun v : Place E => atPlace v (b k) := by
    ext v i
    conv_lhs => rw [← b.sum_repr x]
    simp only [Finset.sum_apply, Pi.smul_apply, atPlace_apply, map_sum, Rat.smul_def, map_mul, map_ratCast, smul_eq_mul]
  conv_rhs => rw [← b.sum_repr x, map_sum]
  rw [expand, map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_smul, ← Rat.cast_smul_eq_qsmul ℚ, map_ratCast_smul φ ℚ ℝ, ← congrFun hΦ k]; rfl

/-- The coordinates `φ` extend to an isometry of `⨁_v ℝ^ι`, which maps `⨁_v W_v` into the span of `φ(W)`. -/
theorem Metric.Realizes.exists_isometry {h : Metric E ι} (r : h.Realizes φ) :
    ∃ Φ : (Place E → ι → ℝ) →ₗ[ℝ] F, (∀ x, Φ (fun v => atPlace v x) = φ x) ∧
      (∀ x y, ⟪Φ x, Φ y⟫_ℝ = mean fun v => x v ⬝ᵥ h.gram v *ᵥ y v) ∧
      ∀ W x, (∀ v, x v ∈ spanAt W v) → Φ x ∈ linearSpan (imageZ φ W) := by
  obtain ⟨Φ, hΦ⟩ := exists_extension φ
  refine ⟨Φ, hΦ, LinearMap.congr_fun₂ (f := (innerₗ F).compl₁₂ Φ Φ)
    (g := .mk₂ ℝ (fun x y => mean fun v => x v ⬝ᵥ h.gram v *ᵥ y v)
      (fun _ _ _ => by simp [mean_add]) (fun _ _ _ => by simp [mean_mul_left])
      (fun _ _ _ => by simp [mulVec_add, mean_add]) fun _ _ _ => by simp [mulVec_smul, mean_mul_left])
    (LinearMap.ext_on_range span_atPlace fun x => LinearMap.ext_on_range span_atPlace fun y => ?_), fun W x hx => ?_⟩
  · simpa [hΦ, Metric.inner_real, Metric.bilinearAt_real] using r.inner_eq x y
  · refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span Φ (mem_span_places.2 hx))
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨w, hw, (hΦ w).symm⟩

namespace HermitianLattice

variable [FiniteDimensional ℝ F] [DecidableEq ι] {M : HermitianLattice E ι} (r : M.metric.Realizes φ)
include r

/-- After P01 Definition 10.3, and proof of Lemma 15.7, last paragraph: the Euclidean norm of the quotient `M / W` over
`𝓞` is the norm of the orthogonal projection along `W_ℝ`. -/
theorem norm_quotient (W : M.Saturated) (x : ι → E) :
    ‖(linearSpan (imageZ φ W.1))ᗮ.starProjection (φ x)‖ =
      (M.quotient W).metric.norm (quotientMatrix W.span *ᵥ x) := by
  obtain ⟨Φ, hΦ, inner_Φ, mem_sp⟩ := r.exists_isometry
  choose y same orth norm using fun v => M.metric.exists_proj_pushForward (quotientMatrix_surjective W.span) v
    (atPlace v x)
  have proj : (linearSpan (imageZ φ W.1))ᗮ.starProjection (φ x) = Φ y := by
    refine Euclid.projAlong_eq_of ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      have killed : quotientMatrix W.span *ᵥ w = 0 := (ker_quotientMatrix W.span).ge (Submodule.subset_span hw)
      simp [← hΦ, inner_Φ, ← Metric.form_real, orth, ← atPlace_mulVec, killed, mean]
    · rw [← hΦ, ← map_sub]
      refine mem_sp _ _ fun v => (mem_spanAt_iff (ker_quotientMatrix W.span)).2 ?_
      rw [Pi.sub_apply, mulVec_sub, same, sub_self]
  simp only [proj, norm_eq_sqrt_real_inner, inner_Φ, Metric.norm, Metric.inner_self, Metric.squaredNormAt,
    atPlace_mulVec, ← Metric.squaredNormOver_real, ← norm]
  rfl

/-- After P01 Definition 10.3, and proof of Lemma 15.7, last paragraph: the lattice `b / a` over `𝓞`, with its Euclidean
norm, is the orthogonal projection of `b` along `a_ℝ`. -/
theorem exists_realizes_subquotient (a b : M.Saturated) :
    ∃ ψ : _ →+ F, (M.subquotient a b).metric.Realizes ψ ∧
      imageZ ψ (M.subquotient a b).carrierModule = Euclid.quotientLattice (imageZ φ a.1) (imageZ φ b.1) ∧
      ∀ x, ψ (quotientMatrix a.span *ᵥ x) = (linearSpan (imageZ φ a.1))ᗮ.starProjection (φ x) := by
  obtain ⟨g, hg⟩ := (quotientMatrix a.span).mulVecLin.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (quotientMatrix_surjective _))
  replace hg (y) : quotientMatrix a.span *ᵥ g y = y := LinearMap.congr_fun hg y
  let P : F →+ F := (linearSpan (imageZ φ a.1))ᗮ.starProjection
  have same (x) : P (φ (g (quotientMatrix a.span *ᵥ x))) = P (φ x) := by
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← norm_eq_zero]
    exact (norm_quotient r a _).trans (by rw [mulVec_sub, hg, sub_self, ← Metric.norm_emb, map_zero, norm_zero])
  refine ⟨P.comp (φ.comp g.toAddMonoidHom), fun y => (norm_quotient r a _).trans (congrArg _ (hg y)),
    le_antisymm ?_ ?_, same⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (same x).symm⟩
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, same x⟩

end HermitianLattice

end QL
