/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Hermitian.Isometry
public import QL.Lattice.Hermitian.Filtration.Canonical
import QL.Lattice.Hermitian.Metric.Quotient
import QL.LinAlg.Field.Perp

/-! # Duals of subquotients ((Duality) of P01 Lemma 10.5, Corollary 10.8 (c)) -/

public section

namespace QL.HermitianLattice

open NumberField Matrix

variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] {ι : Type} [Fintype ι] [DecidableEq ι]
  (M : HermitianLattice E ι 𝕜) [M.Full]

/-- (Duality) of P01 Lemma 10.5, `W^⊥ = (M / W)^∨`: the composition with the projection is an isometry. -/
theorem isIsometry_dual_quotient (W : M.Saturated) :
    (M.quotient W).dual.IsIsometryOnto (quotientMatrix W.span)ᵀ ((M.perp W).asLattice) :=
  ⟨(congrArg _ (dualModule_imageUnder ..)).trans (M.imageUnder_perp W), fun v x _ => by
    rw [show (M.quotient W).dual = _ from M.dual_pushForward _]
    exact (M.dual.metric.squaredNormAt_pullBack _ (injective_transpose_mulVec (quotientMatrix_surjective _)) v x).symm⟩

/-- (Duality) of P01 Lemma 10.5, `M^∨ / W^⊥ = W^∨`: the restriction of functionals to `W` induces an isometry. The
columns of `subMat W.span` are the coordinates of `W`. -/
theorem exists_isIsometry_quotient_dual (W : M.Saturated) :
    ∃ A, (M.dual.quotient (M.perp W)).IsIsometryOnto A W.asLattice.coords.dual ∧
    A * quotientMatrix (M.perp W).span = (subMat W.span)ᵀ := by
  have ker_eq := (ker_quotientMatrix _).trans (M.span_perp W (range_subMat _))
  obtain ⟨A, hA⟩ := Matrix.exists_mul_eq_of_ker_le ker_eq.le
  have coords_eq : W.asLattice.coords = M.pull _ (subMat_injective W.span) :=
    HermitianLattice.ext (Submodule.ext fun x =>
    ⟨fun h => W.2.le h, fun h => W.2.mem _ h ((range_subMat W.span).le ⟨x, rfl⟩)⟩) rfl
  have dual_eq : W.asLattice.coords.dual = M.dual.pushForward _ _ :=
    (by simp only [coords_eq]; rfl : _ = _).trans (M.dual_pull _)
  refine ⟨A, ⟨by rw [dual_eq]; exact (imageUnder_imageUnder ..).trans (congrArg (imageUnder · _) hA), ?_⟩, hA⟩
  rintro v _ ⟨x, -, rfl⟩
  have injective : Function.Injective (1 : Matrix ι ι E).mulVec := fun _ _ h => by simpa using h
  have forms := M.dual.metric.form_pushForward_pullBack (v := v) injective (quotientMatrix_surjective _)
    (Matrix.surjective_transpose_mulVec
    (subMat_injective W.span)) (by simp) (by rw [Matrix.mul_one, ker_eq]) (atPlace v x) (atPlace v x)
  rw [show M.dual.metric.pullBack 1 injective = M.dual.metric from Metric.ext (by simp [Metric.pullBack]),
    Matrix.mul_one, ← atPlace_mulVec, ← atPlace_mulVec] at forms
  rw [dual_eq]
  exact (congrArg (Metric.squaredNormAt _ v) ((mulVec_mulVec x A _).trans (congrArg (· *ᵥ x) hA))).trans
    (congrArg RCLike.re forms)

/-- (Duality) of P01 Lemma 10.5 for subquotients, `a^⊥ / b^⊥ = (b / a)^∨`: the isometry sends the class of `u ∈ a^⊥` to
the functional on `b / a` that `u` induces. -/
theorem exists_isIsometry_subquotient_dual {a b : M.Saturated} (hab : a ≤ b) :
    ∃ A, (M.dual.subquotient (M.perp b) (M.perp a)).IsIsometryOnto A (M.subquotient a b).coords.dual ∧
      ∀ u ∈ (M.perp a).1, ∀ x z, subMat (M.subquotient a b).span *ᵥ z = quotientMatrix a.span *ᵥ x →
        (A *ᵥ quotientMatrix (M.perp b).span *ᵥ u) ⬝ᵥ z = u ⬝ᵥ x := by
  have hQ := quotientMatrix_surjective a.span
  have hS := subMat_injective (M.subquotient a b).span
  have range_eq : LinearMap.range (subMat (M.subquotient a b).span).mulVecLin =
      LinearMap.range (quotientMatrix a.span * subMat b.span).mulVecLin := by
    rw [range_subMat, mulVecLin_mul, LinearMap.range_comp, range_subMat]
    exact span_imageUnder ..
  have ker_eq : LinearMap.ker (quotientMatrix (M.perp b).span * (quotientMatrix a.span)ᵀ).mulVecLin =
      LinearMap.ker (subMat (M.subquotient a b).span)ᵀ.mulVecLin := by
    rw [mulVecLin_mul, LinearMap.ker_comp, ker_quotientMatrix, M.span_perp b (range_subMat _), ← LinearMap.ker_comp,
      ← mulVecLin_mul, ← transpose_mul]
    rw [range_mulVecLin, range_mulVecLin] at range_eq
    exact (ker_le_ker_iff.2 range_eq.le).antisymm (ker_le_ker_iff.2 range_eq.ge)
  obtain ⟨A, hA⟩ := Matrix.exists_mul_eq_of_ker_le ker_eq.le
  have A_mulVec w : A *ᵥ quotientMatrix (M.perp b).span *ᵥ (quotientMatrix a.span)ᵀ *ᵥ w =
      (subMat (M.subquotient a b).span)ᵀ *ᵥ w := by
    rw [← hA, ← mulVec_mulVec, ← mulVec_mulVec]
  have coords_eq : (M.subquotient a b).coords = (M.quotient a).pull _ hS := by
    refine HermitianLattice.ext (Submodule.ext fun z => ⟨fun ⟨x, hx, h⟩ => ⟨x, b.2.le hx, h⟩, fun ⟨x, hx, h⟩ => ?_⟩) rfl
    obtain ⟨y, hy⟩ := range_eq.le ⟨z, rfl⟩
    have diff_mem : x - subMat b.span *ᵥ y ∈ a.span := (ker_quotientMatrix _).le (by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub, mulVec_mulVec, sub_eq_zero]
      exact h.trans hy.symm)
    have mem : subMat b.span *ᵥ y ∈ b.span := (range_subMat b.span).le ⟨y, rfl⟩
    exact ⟨x, b.2.mem x hx (sub_add_cancel x _ ▸ add_mem (Sat.span_le_span.2 hab diff_mem) mem), h⟩
  have dual_eq : (M.subquotient a b).coords.dual = (M.dual.pull _ (injective_transpose_mulVec hQ)).pushForward _
      (Matrix.surjective_transpose_mulVec hS) := by
    rw [← M.dual_pushForward, ← dual_pull]
    simp only [coords_eq]; rfl
  refine ⟨A, ⟨?_, ?_⟩, ?_⟩
  · rw [dual_eq]
    change imageUnder A (imageUnder _ (M.perp a).1) = _
    rw [← M.imageUnder_perp, imageUnder_imageUnder, imageUnder_imageUnder, Matrix.mul_assoc, hA]
    rfl
  · rintro v _ ⟨_, hu, rfl⟩
    obtain ⟨w, -, rfl⟩ := (M.imageUnder_perp a).ge hu
    have perp_le : (M.perp b).1 ≤ (M.perp a).1 := fun u hu =>
      M.mem_perp.2 ⟨(M.mem_perp.1 hu).1, fun x hx => (M.mem_perp.1 hu).2 x (hab hx)⟩
    have ker_le : LinearMap.ker (quotientMatrix (M.perp b).span).mulVecLin ≤
        LinearMap.range (quotientMatrix a.span)ᵀ.mulVecLin :=
      (ker_quotientMatrix _).trans_le
        (Submodule.span_le.2 fun u hu => ((M.imageUnder_perp a).ge (perp_le hu)).imp fun _ h => h.2)
    have forms := M.dual.metric.form_pushForward_pullBack (v := v) (injective_transpose_mulVec hQ)
      (quotientMatrix_surjective _)
      (Matrix.surjective_transpose_mulVec hS) ker_le ker_eq (atPlace v w) (atPlace v w)
    rw [← atPlace_mulVec, ← atPlace_mulVec, ← mulVec_mulVec] at forms
    rw [dual_eq]
    exact (congrArg (Metric.squaredNormAt _ v) (A_mulVec w)).trans (congrArg RCLike.re forms)
  · intro u hu x z h
    obtain ⟨w, -, rfl⟩ := (M.imageUnder_perp a).ge hu
    refine (congrArg (· ⬝ᵥ z) (A_mulVec w)).trans ?_
    rw [LinearMap.restrictScalars_apply, mulVecLin_apply, mulVec_transpose, mulVec_transpose, ← dotProduct_mulVec,
      ← dotProduct_mulVec, h]

variable [AllPlaces E 𝕜]

/-- P01 Corollary 10.8 (c), first assertion: the successive quotients of the canonical filtration of `M^∨` are the
`Q_i^∨`. -/
theorem isometric_subquotient_term_dual {i : ℕ} (hi : i < M.degree.len) :
    (M.dual.subquotient (M.dual.degree.term i) (M.dual.degree.term (i + 1))).Isometric
      (M.subquotient (M.degree.term (M.degree.len - (i + 1))) (M.degree.term (M.degree.len - i))).coords.dual := by
  rw [M.term_dual.2 i hi.le, M.term_dual.2 _ hi]
  exact (M.exists_isIsometry_subquotient_dual ((M.isFlag_term.1.lt _ (by omega)).le.trans_eq
    (congrArg _ (by omega)))).imp fun _ h => h.1

omit [M.Full] in
/-- P01 Corollary 10.8 (c), first assertion, for a lattice of any rank: the successive quotients for `M^∨` are the
`Q_i^∨`. -/
theorem isometric_subquotient_term_dual_coords {i : ℕ} (hi : i < M.degree.len) :
    (M.coords.dual.subquotient (M.coords.dual.degree.term i) (M.coords.dual.degree.term (i + 1))).Isometric
      (M.subquotient (M.degree.term (M.degree.len - (i + 1))) (M.degree.term (M.degree.len - i))).coords.dual := by
  obtain ⟨e, he⟩ := M.exists_iso_coords
  refine (M.coords.isometric_subquotient_term_dual (hi.trans_eq e.len_eq.symm)).trans
    (Isometric.dual_coords (.symm (isometric_subquotient_pull _ ?_ ?_))) <;>
    exact .trans (by rw [e.map_term, e.len_eq]) (he _)

end QL.HermitianLattice
