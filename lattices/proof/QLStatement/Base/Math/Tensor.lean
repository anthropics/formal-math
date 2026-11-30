/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Vectors
public import PaperDetails.Common.Tensors

/-! TRUSTED. The lemmas on exterior powers and tensor products (`Common/Exterior`, `Common/Tensors`)
that definitions need, here, in `Base/Number/Products`, `P01/Three` and `P01/Lemmas/Three`. -/

public section

namespace QL

/-! ## Exterior powers -/

section

open Matrix Set.powersetCard

variable {R R' : Type*} [CommRing R] [CommRing R'] {l m n δ c : ℕ}

theorem compound_apply (g : Matrix (Fin m) (Fin n) R) (S : IndexSubset m c) (T : IndexSubset n c) :
    compound c g S T = (g.submatrix S.increasingList T.increasingList).det := rfl

/-- `compound c g` is the matrix of Mathlib's `exteriorPower.map`. -/
theorem toMatrix_exteriorPower_map (g : Matrix (Fin m) (Fin n) R) :
    LinearMap.toMatrix ((Pi.basisFun R (Fin n)).exteriorPower c) ((Pi.basisFun R (Fin m)).exteriorPower c)
      (exteriorPower.map c (toLin' g)) = compound c g := by
  ext S T
  rw [LinearMap.toMatrix_apply, exteriorPower.basis_apply, exteriorPower.map_apply_ιMulti_family,
    exteriorPower.basis_repr_apply, exteriorPower.ιMulti_family, exteriorPower.ιMultiDual_apply_ιMulti,
    compound_apply, ← det_transpose]
  congr 1
  ext i j
  simp [toLin'_apply]

/-- The Cauchy-Binet formula. -/
theorem compound_mul (g : Matrix (Fin l) (Fin m) R) (h : Matrix (Fin m) (Fin n) R) :
    compound c (g * h) = compound c g * compound c h := by
  rw [← toMatrix_exteriorPower_map, ← toMatrix_exteriorPower_map, ← toMatrix_exteriorPower_map,
    ← LinearMap.toMatrix_comp, ← exteriorPower.map_comp, toLin'_mul]

theorem compound_transpose (g : Matrix (Fin m) (Fin n) R) : compound c gᵀ = (compound c g)ᵀ := by
  ext S T
  rw [transpose_apply, compound_apply, compound_apply, ← det_transpose, transpose_submatrix, transpose_transpose]

theorem compound_map (f : R →+* R') (g : Matrix (Fin m) (Fin n) R) :
    compound c (g.map f) = (compound c g).map f := by
  ext S T
  rw [map_apply, compound_apply, compound_apply, f.map_det]
  rfl

/-- A diagonal matrix `t` acts on `e_S` by the product of the `t i` with `i ∈ S`. -/
theorem compound_diagonal (t : Fin δ → R) :
    compound c (diagonal t) = diagonal fun S : IndexSubset δ c => ∏ i ∈ S.1, t i := by
  ext S T
  rw [compound_apply, diagonal_apply]
  split_ifs with h
  · subst h
    rw [show (diagonal t).submatrix S.increasingList S.increasingList = diagonal (t ∘ S.increasingList) from
      submatrix_diagonal_embedding t S.increasingList.toEmbedding, det_diagonal, ← Finset.prod_coe_sort S.1 t]
    exact Fintype.prod_equiv (orderIsoOfFin S).toEquiv _ _ fun i => rfl
  · obtain ⟨i, hiS, hiT⟩ := (exists_mem_notMem_iff_ne S T).1 h
    obtain ⟨a, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem S i).2 hiS
    refine det_eq_zero_of_row_eq_zero a fun b => ?_
    rw [submatrix_apply, diagonal_apply_ne]
    rintro e
    exact hiT (e ▸ (mem_range_ofFinEmbEquiv_symm_iff_mem T _).1 ⟨b, rfl⟩)

theorem increasingList_head (h : c ≤ δ) : (head h).increasingList = Fin.castLEOrderEmb h :=
  ofFinEmbEquiv.symm_apply_apply _

/-- The same set of indices, with its cardinality written as `c'`. -/
@[expose] def IndexSubset.cast {c' : ℕ} (h : c = c') (S : IndexSubset δ c) : IndexSubset δ c' := ⟨S.1, h ▸ S.2⟩

theorem IndexSubset.increasingList_mem (S : IndexSubset δ c) (r : Fin c) : S.increasingList r ∈ S.1 :=
  (mem_range_ofFinEmbEquiv_symm_iff_mem S _).1 ⟨r, rfl⟩

end

/-! ## Tensor products of a family of factors -/

open Matrix

variable {R : Type*} [CommRing R] {J : Type*} [Fintype J] {σ τ υ : J → Type*}

theorem tensorOfFamily_apply (x : ∀ j, σ j → R) (a) : tensorOfFamily x a = ∏ j, x j (a j) := rfl

theorem tensorMatrixOfFamily_map {R' : Type*} [CommRing R'] (f : R →+* R') (A : ∀ j, Matrix (τ j) (σ j) R) :
    (tensorMatrixOfFamily A).map f = tensorMatrixOfFamily fun j => (A j).map f :=
  Matrix.ext fun _ _ => map_prod f ..

theorem tensorMatrixOfFamily_transpose (A : ∀ j, Matrix (τ j) (σ j) R) :
    (tensorMatrixOfFamily A)ᵀ = tensorMatrixOfFamily fun j => (A j)ᵀ := rfl

theorem tensorMatrixOfFamily_diagonal [∀ j, DecidableEq (σ j)] (z : ∀ j, σ j → R) :
    (tensorMatrixOfFamily fun j => diagonal (z j)) = diagonal (tensorOfFamily z) := by
  ext a b
  simp [tensorMatrixOfFamily, tensorOfFamily_apply, diagonal_apply, Finset.prod_ite_zero, funext_iff]

variable [DecidableEq J] [∀ j, Fintype (σ j)]

theorem tensorOfFamily_dotProduct (x y : ∀ j, σ j → R) : tensorOfFamily x ⬝ᵥ tensorOfFamily y = ∏ j, x j ⬝ᵥ y j := by
  simp only [tensorOfFamily_apply, dotProduct, ← Finset.prod_mul_distrib, Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem tensorMatrixOfFamily_mul (A : ∀ j, Matrix (τ j) (σ j) R) (B : ∀ j, Matrix (σ j) (υ j) R) :
    tensorMatrixOfFamily A * tensorMatrixOfFamily B = tensorMatrixOfFamily fun j => A j * B j :=
  Matrix.ext fun a b => tensorOfFamily_dotProduct (fun j => A j (a j)) fun j => (B j).col (b j)

end QL
