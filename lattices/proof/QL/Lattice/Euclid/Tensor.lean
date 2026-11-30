/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Euclid.Tensor
public import QL.Lattice.Euclid.Dual.Basic
public import QL.Lattice.Euclid.Sub.Extension
import QL.Comb.Segments
import QL.LinAlg.Integer.Flag

/-! # Tensor products of lattices, in any model of the tensor product of two Euclidean spaces -/

public section

namespace QL.Euclid

open InnerProductSpace (gramSchmidt)
open Submodule Matrix
open scoped RealInnerProductSpace Pointwise

variable {F G H : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] {t : F →ₗ[ℝ] G →ₗ[ℝ] H} {L : Submodule ℤ F}
  {M : Submodule ℤ G} {α β : Type} {x : F} {y : G}

theorem mem_linearSpan_tensorBy (hx : x ∈ linearSpan L) (hy : y ∈ linearSpan M) :
    t x y ∈ linearSpan (tensorBy t L M) := by
  have := apply_mem_map₂ t hx hy
  rw [map₂_span_span] at this
  refine span_mono ?_ this
  rintro _ ⟨v, hv, w, hw, rfl⟩
  exact mem_tensorBy hv hw

theorem tensorBy_spannedLattice (b : α → F) (c : β → G) :
    tensorBy t (spannedLattice b) (spannedLattice c) = spannedLattice fun p : α × β => t (b p.1) (c p.2) := by
  rw [tensorBy_eq_map₂, map₂_span_span]
  exact congrArg _ (Set.image2_range ..)

theorem tensorBy_smul_left (c : ℝ) : tensorBy t (c • L) M = c • tensorBy t L M := by
  simp only [tensorBy_eq_map₂, smul_eq_linearImage, linearImage, map₂_map_left, map_map₂]
  exact congrArg (map₂ · L M) (LinearMap.ext₂ fun x y => t.map_smul₂ c x y)

namespace IsTensor

variable (ht : IsTensor t)
include ht

/-- P02, proof of Lemma 3.2 (d): `Λ ⊗ Π₁` is primitive in `Λ ⊗ Π`, and the quotient is the image of `Λ` under the map
`x ↦ x ⊗ p̃_m`. -/
theorem along_tensorBy [FiniteDimensional ℝ H] {k : ℕ} {p : Fin (k + 1) → G} (hp : IsBasis p M) :
    IsSaturated (tensorBy t L (spannedLattice (p ∘ Fin.castLE k.le_succ))) (tensorBy t L M) ∧
      quotientLattice (tensorBy t L (spannedLattice (p ∘ Fin.castLE k.le_succ))) (tensorBy t L M) =
        linearImage (t.flip (gramSchmidt ℝ p (.last k))) L := by
  obtain ⟨mem, orth⟩ := isGramSchmidt_innerₗ p (.last k)
  rw [Fin.image_Iio_last, ← linearSpan_spannedLattice] at mem orth
  set M₁ := spannedLattice (p ∘ Fin.castLE k.le_succ)
  set g := gramSchmidt ℝ p (.last k)
  have split : tensorBy t L M = tensorBy t L M₁ ⊔ linearImage (t.flip (p (.last k))) L := by
    rw [← hp.spannedLattice_eq, ← flag_of_le p le_rfl, show flag p (k + 1) = _ from flag_succ p (.last k),
      Fin.val_last, flag_eq_spannedLattice _ k.le_succ, tensorBy_eq_map₂, map₂_sup_right,
        map₂_span_singleton_eq_map_flip,
      tensorBy_eq_map₂]
    rfl
  have lifts : Lifts (tensorBy t L M₁) L (t.flip (p (.last k))) (t.flip g) := by
    refine ⟨disjoint_def.2 fun v _ zero => ?_, fun v _ => (mem_orthogonal' _ _).2 fun X hX => ?_,
      fun v hv => map_sub (t v) (p (.last k)) g ▸ mem_linearSpan_tensorBy hv mem⟩
    · simpa [ht.norm_apply, hp.gramSchmidtVector_ne_zero, g] using congrArg norm (show t v g = 0 from zero)
    · refine (span_le (p := LinearMap.ker (innerₗ _ (t v g)))).2 (fun X hX => ?_) hX
      refine (span_le (p := (LinearMap.ker (innerₗ _ (t v g))).restrictScalars ℤ)).2 ?_ hX
      rintro _ ⟨w, -, x, hx, rfl⟩
      simp [ht v g w x, inner_eq_zero_symm.1 (orth x (subset_span hx) :)]
  exact split ▸ ⟨lifts.isSat, lifts.along_eq⟩

variable [Fintype α] [Fintype β] {b : α → F} {c : β → G}

/-- The products of the members of two bases are a basis of `L ⊗ M`. -/
theorem isBasis (hb : IsBasis b L) (hc : IsBasis c M) :
    IsBasis (fun p : α × β => t (b p.1) (c p.2)) (tensorBy t L M) := by
  refine ⟨posDef_gram_iff_linearIndependent.1 ?_,
    by rw [← tensorBy_spannedLattice, hb.spannedLattice_eq, hc.spannedLattice_eq]⟩
  rw [ht.gram_eq]
  exact (posDef_gram_of_linearIndependent hb.indep).kronecker (posDef_gram_of_linearIndependent hc.indep)

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ G] (hL : IsDiscreteLattice L) (hM : IsDiscreteLattice M)
include hL hM

theorem rk_tensorBy : latticeRank (tensorBy t L M) = latticeRank L * latticeRank M := by
  obtain ⟨b, hb⟩ := exists_isBasis hL
  obtain ⟨c, hc⟩ := exists_isBasis hM
  simpa using (ht.isBasis hb hc).latticeRank_eq_card

variable [FiniteDimensional ℝ H]

theorem isLat_tensorBy : IsDiscreteLattice (tensorBy t L M) :=
  have ⟨_, hb⟩ := exists_isBasis hL
  have ⟨_, hc⟩ := exists_isBasis hM
  (ht.isBasis hb hc).isLat

theorem covol_tensorBy : covolume (tensorBy t L M) = covolume L ^ latticeRank M * covolume M ^ latticeRank L := by
  obtain ⟨b, hb⟩ := exists_isBasis hL
  obtain ⟨c, hc⟩ := exists_isBasis hM
  have basis := ht.isBasis hb hc
  have pos := mul_pos (pow_pos hL.covol_pos (latticeRank M)) (pow_pos hM.covol_pos (latticeRank L))
  rw [← pow_left_inj₀ basis.isLat.covol_pos.le pos.le two_ne_zero, basis.covol_sq, ht.gram_eq, det_kronecker,
    ← hb.covol_sq, ← hc.covol_sq, Fintype.card_fin, Fintype.card_fin]
  ring

theorem nd_tensorBy (hL0 : L ≠ ⊥) (hM0 : M ≠ ⊥) :
    normalizedDet (tensorBy t L M) = normalizedDet L * normalizedDet M := by
  have h := ht.isLat_tensorBy hL hM
  have rank_ne := mul_ne_zero (hL.rk_eq_zero_iff.not.2 hL0) (hM.rk_eq_zero_iff.not.2 hM0)
  rw [← pow_left_inj₀ h.nd_pos.le (mul_pos hL.nd_pos hM.nd_pos).le rank_ne, ← ht.rk_tensorBy hL hM, h.nd_pow,
    ht.covol_tensorBy hL hM, ht.rk_tensorBy hL hM, ← hL.nd_pow, ← hM.nd_pow]
  ring

theorem dual_tensorBy : dual (tensorBy t L M) = tensorBy t (dual L) (dual M) := by
  have h := ht.isLat_tensorBy hL hM
  have le : tensorBy t (dual L) (dual M) ≤ dual (tensorBy t L M) := by
    obtain ⟨b, hb⟩ := exists_isBasis hL
    obtain ⟨c, hc⟩ := exists_isBasis hM
    refine span_le.2 ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    refine mem_dual.2 ⟨mem_linearSpan_tensorBy hx.1 hy.1, fun w hw => ?_⟩
    obtain ⟨z, rfl⟩ := mem_spannedLattice.1 ((ht.isBasis hb hc).spannedLattice_eq.ge hw)
    choose i hi using fun k => (mem_dual.1 hx).2 _ (hb.mem k)
    choose j hj using fun l => (mem_dual.1 hy).2 _ (hc.mem l)
    exact ⟨∑ p, z p * (i p.1 * j p.2), by simp [inner_sum, real_inner_smul_right, ht _ _ _ _, hi, hj]⟩
  refine (h.isLat_dual.eq_of_covol_le le ?_ (le_of_eq ?_)).symm
  · rw [ht.rk_tensorBy hL.isLat_dual hM.isLat_dual, h.rk_dual, ht.rk_tensorBy hL hM, hL.rk_dual, hM.rk_dual]
  · rw [ht.covol_tensorBy hL.isLat_dual hM.isLat_dual, eq_inv_of_mul_eq_one_left h.covol_dual,
      eq_inv_of_mul_eq_one_left hL.covol_dual, eq_inv_of_mul_eq_one_left hM.covol_dual, ht.covol_tensorBy hL hM,
      hL.rk_dual, hM.rk_dual, mul_inv, inv_pow, inv_pow]

end IsTensor

/-! ## In the space of families of columns -/

variable {ι : Type} [Fintype ι] {P : Submodule ℤ (EuclideanSpace ℝ ι)}

/-- `L ⊗ Π` is a lattice of rank `rk L · rk Π`, with span `W ⊗ E` if `Π` has full rank. -/
theorem isLat_latTensor [FiniteDimensional ℝ F] (h : IsDiscreteLattice L) (hP : IsDiscreteLattice P) :
    IsDiscreteLattice (latTensor L P) ∧ latticeRank (latTensor L P) = latticeRank L * latticeRank P ∧
      (linearSpan P = ⊤ → linearSpan (latTensor L P) = subTensor (linearSpan L) ι) := by
  refine ⟨isTensor_tmul.isLat_tensorBy h hP, isTensor_tmul.rk_tensorBy h hP,
    fun top => le_antisymm (span_le.2 fun X hX => ?_) fun X hX => ?_⟩
  · refine (span_le (p := (subTensor (linearSpan L) ι).restrictScalars ℤ)).2 ?_ hX
    rintro _ ⟨v, hv, x, -, rfl⟩
    exact tmul_mem_subTensor (subset_span hv) x
  · classical
    rw [← sum_tmul_single X]
    exact sum_mem fun i _ => mem_linearSpan_tensorBy (mem_subTensor.1 hX i) (top.ge trivial)

end QL.Euclid
