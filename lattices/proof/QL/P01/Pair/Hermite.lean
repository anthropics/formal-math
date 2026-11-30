/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Groups.ClassState
public import QL.P01.Pair.Basic
public import QL.Data.Matrix.Basic
import QL.LinAlg.Field.Rank
import QL.Lattice.Euclid.Sub.Primitive

/-! # The Hermite normal form of a tuple (Definition 3.2, Lemma 3.3)

A tuple of vectors of a lattice is the integer matrix whose columns are their coordinates in a fixed basis. So the bases
are the invertible integer matrices, and `B T` is the product of matrices. -/

public section

namespace QL.Sieve

open Matrix

variable {r ν : ℕ}

theorem rank_eq_iff {M : Matrix (Fin r) (Fin ν) ℤ} : (ratM M).rank = r ↔ LinearIndependent ℤ M.row :=
  by rw [← linearIndependent_row_map_intCast (K := ℚ), ← rank_eq_card_iff_row, Fintype.card_fin]

/-- PAPER. Definition 3.2, in the printed words. -/
theorem isHNF_iff {T : Matrix (Fin r) (Fin ν) ℤ} : IsHNF T ↔ (ratM T).rank = r ∧ ∃ j : Fin r → Fin ν, StrictMono j ∧
    ∀ i, (∀ c < j i, T i c = 0) ∧ 0 < T i (j i) ∧ ∀ l < i, 0 ≤ T l (j i) ∧ T l (j i) < T i (j i) :=
  ⟨fun h => ⟨rank_eq_iff.2 h.linearIndependent, h⟩, And.right⟩

/-- PAPER. After Definition 3.2: for `M` of rank `r` there is exactly one `U ∈ GL_r(ℤ)` with `U⁻¹ M` in Hermite normal
form, and `U⁻¹ M` is `hnf M`. -/
theorem existsUnique_hnf {M : Matrix (Fin r) (Fin ν) ℤ} (hM : (ratM M).rank = r) :
    (∃! U : GL (Fin r) ℤ, IsHNF ((U⁻¹).1 * M)) ∧ ∀ U : GL (Fin r) ℤ, IsHNF ((U⁻¹).1 * M) → (U⁻¹).1 * M = hnf M := by
  have indep : LinearIndependent ℤ M.row := rank_eq_iff.1 hM
  have unique (U : GL (Fin r) ℤ) (h : IsHNF ((U⁻¹).1 * M)) : hnf M = (U⁻¹).1 * M ∧ hnfTransform M = U := by
    simpa only [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul] using
      hnf_mul ((isUnit_iff_isUnit_det _).1 U.isUnit) h
  obtain ⟨U, hU⟩ := (isUnit_iff_isUnit_det _).2 (isUnit_det_hnfTransform indep)
  have reduced : (U⁻¹).1 * M = hnf M := by
    conv_lhs => rw [← hnfTransform_mul indep, ← hU, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  refine ⟨⟨U, by simpa only [reduced] using isHNF_hnf indep, fun V hV => Units.ext ?_⟩,
    fun V hV => (unique V hV).1.symm⟩
  rw [hU, (unique V hV).2]

/-- PAPER. After Definition 3.2: the Hermite normal form of a basis of a subgroup does not depend on the basis: it is
the only basis in Hermite normal form. -/
theorem eq_hnf_of_span_eq {M T : Matrix (Fin r) (Fin ν) ℤ} (normal : IsHNF T)
    (h : Submodule.span ℤ (Set.range T.row) = Submodule.span ℤ (Set.range M.row)) : T = hnf M :=
  normal.hnfBasis_rowSpan.symm.trans (congrArg (hnfBasis r) h)

/-- The tuple `Y` spans `J_ℚ`. -/
@[expose] def Spans (Y : Matrix (Fin r) (Fin ν) ℤ) : Prop := Submodule.span ℚ (Set.range fun j => ratV (Yᵀ j)) = ⊤

/-- The pairs `(B, T)` of a basis of `J^♯` and a matrix of rank `r` in Hermite normal form. -/
@[expose] def pairs (r ν : ℕ) : Set (Matrix (Fin r) (Fin r) ℤ × Matrix (Fin r) (Fin ν) ℤ) :=
  {p | IsUnit p.1.det ∧ IsHNF p.2}

/-- Proof of Lemma 3.3, first sentence: `Y` spans `J_ℚ` if and only if the matrix has rank `r` (`rank_eq_iff`). -/
theorem spans_iff {Y : Matrix (Fin r) (Fin ν) ℤ} : Spans Y ↔ LinearIndependent ℤ Y.row :=
  (span_row_eq_top_iff (A := (ratM Y)ᵀ)).trans Matrix.linearIndependent_row_map_intCast

end QL.Sieve

namespace QL.Pair

/-! ## Lemma 3.3 for every lattice; a tuple of vectors of `L` is a map `Fin n → L` -/

open Matrix Real

variable {ι : Type} {r ν : ℕ} {L : Submodule ℤ (ι → ℚ)}

variable {M M' : Type} [AddCommGroup M] [AddCommGroup M']

theorem comb_one (B : Fin r → M) : comb B 1 = B := by
  ext j
  simp [comb, one_apply]

theorem comb_comb {n : ℕ} (B : Fin r → M) (U : Matrix (Fin r) (Fin n) ℤ) (T : Matrix (Fin n) (Fin ν) ℤ) :
    comb (comb B U) T = comb B (U * T) := by
  ext j
  simp only [comb, Finset.smul_sum, smul_smul, mul_apply, Finset.sum_smul, mul_comm]
  exact Finset.sum_comm

theorem map_comb (f : M →ₗ[ℤ] M') (B : Fin r → M) (T : Matrix (Fin r) (Fin ν) ℤ) :
    comb (f ∘ B) T = f ∘ comb B T := by
  ext j
  simp [comb]

theorem vecs_comb (B : Fin r → L) (T : Matrix (Fin r) (Fin ν) ℤ) : vecs (comb B T) = (ratM T)ᵀ * of (vecs B) := by
  ext i j
  simp [vecs, comb, mul_apply]

variable {B : Fin r → L} {T : Matrix (Fin r) (Fin ν) ℤ}

theorem isBasis_iff : IsBasis (vecs B) L ℚ ↔ LinearIndependent ℤ B ∧ Submodule.span ℤ (Set.range B) = ⊤ := by
  have indep_iff : LinearIndependent ℚ (vecs B) ↔ LinearIndependent ℤ B := by
    rw [← L.subtype.linearIndependent_iff L.ker_subtype, LinearIndependent.iff_fractionRing ℤ ℚ]
    rfl
  have span_iff : Submodule.span ℤ (Set.range (vecs B)) = L ↔ Submodule.span ℤ (Set.range B) = ⊤ := by
    rw [← (Submodule.map_injective_of_injective L.injective_subtype).eq_iff, Submodule.map_span, ← Set.range_comp,
      Submodule.map_subtype_top]
    rfl
  rw [← indep_iff, ← span_iff]
  exact ⟨fun h => ⟨h.indep, h.spannedLattice_eq⟩, fun ⟨indep, span⟩ => ⟨indep, span⟩⟩

/-- A basis of `L` is a basis of the `ℤ`-module `L` in the sense of Mathlib. -/
theorem _root_.QL.IsBasis.exists_basis (h : IsBasis (vecs B) L ℚ) : ∃ b : Module.Basis (Fin r) ℤ L, ⇑b = B :=
  have ⟨indep, span⟩ := isBasis_iff.1 h
  ⟨.mk indep span.ge, Module.Basis.coe_mk ..⟩

private theorem toMatrix_comb (b : Module.Basis (Fin r) ℤ L) (T : Matrix (Fin r) (Fin ν) ℤ) :
    b.toMatrix (comb b T) = T := by
  ext i j
  simp [comb, Module.Basis.toMatrix_apply, Finsupp.single_apply]

private theorem _root_.QL.IsBasis.exists_comb (h : IsBasis (vecs B) L ℚ) (Y : Fin ν → L) :
    ∃ T, comb B T = Y := by
  obtain ⟨b, rfl⟩ := h.exists_basis
  exact ⟨b.toMatrix Y, funext fun j => b.sum_toMatrix_smul_self Y j⟩

private theorem _root_.QL.IsBasis.comb_injective (h : IsBasis (vecs B) L ℚ) :
    Function.Injective (comb (ν := ν) B) := by
  obtain ⟨b, rfl⟩ := h.exists_basis
  exact Function.LeftInverse.injective (toMatrix_comb b)

/-- Proof of Lemma 3.3: the bases of `L` are the tuples `B U` with `U ∈ GL_r(ℤ)`. -/
theorem _root_.QL.IsBasis.comb_iff (h : IsBasis (vecs B) L ℚ) {U : Matrix (Fin r) (Fin r) ℤ} :
    IsBasis (vecs (comb B U)) L ℚ ↔ IsUnit U.det := by
  obtain ⟨b, rfl⟩ := h.exists_basis
  rw [isBasis_iff, b.is_basis_iff_det, b.det_apply, toMatrix_comb]

/-- Proof of Lemma 3.3: the tuple `E T` spans `L_ℚ` if and only if `T` has rank `r`. -/
theorem spans_comb_iff [L.IsLattice ℚ] {e : Fin r → L} (he : IsBasis (vecs e) L ℚ) {T : Matrix (Fin r) (Fin ν) ℤ} :
    Spans (comb e T) ↔ Sieve.Spans T := by
  let b := Module.Basis.mk he.indep he.span_eq_top.ge
  have coords : vecs (comb e T) = b.equivFun.symm ∘ fun j => ratV (Tᵀ j) := by
    ext j : 1
    simp [b, vecs, comb, Int.cast_smul_eq_zsmul]
  rw [Spans, Sieve.Spans, coords, Set.range_comp, ← LinearEquiv.coe_coe, ← Submodule.map_span,
    Submodule.map_eq_top_iff]

private theorem injOn_comb : (pairs L r ν).InjOn fun p => comb p.1 p.2 := by
  rintro ⟨B, T⟩ ⟨basis, hnf⟩ ⟨B', T'⟩ ⟨basis', hnf'⟩ (same : comb B T = comb B' T')
  obtain ⟨U, rfl⟩ := basis.exists_comb B'
  have product : T = U * T' := basis.comb_injective (same.trans (comb_comb ..))
  obtain ⟨form, transform⟩ := hnf_mul (T := T) (U := 1) (by simp) hnf
  obtain ⟨form', transform'⟩ := hnf_mul (T := T') (basis.comb_iff.1 basis') hnf'
  rw [← product, ← Matrix.one_mul T] at form' transform'
  rw [← transform', transform, comb_one, ← form', form]

private theorem hnf_mem_pairs (hB : IsBasis (vecs B) L ℚ) (hT : Sieve.Spans T) :
    (comb B (hnfTransform T), hnf T) ∈ pairs L r ν :=
  ⟨hB.comb_iff.2 (isUnit_det_hnfTransform (Sieve.spans_iff.1 hT)), isHNF_hnf (Sieve.spans_iff.1 hT)⟩

private theorem comb_hnf (B : Fin r → L) (hT : Sieve.Spans T) : comb (comb B (hnfTransform T)) (hnf T) = comb B T := by
  rw [comb_comb, hnfTransform_mul (Sieve.spans_iff.1 hT)]

theorem split_comb_of_mem {p : (Fin r → L) × Matrix (Fin r) (Fin ν) ℤ} (hp : p ∈ pairs L r ν) :
    split r (comb p.1 p.2) = p :=
  injOn_comb.leftInvOn_invFunOn hp

/-- `(B_Y, T_Y)` from the coordinates of `Y` in any basis. -/
theorem split_comb [L.IsLattice ℚ] {e : Fin r → L} (he : IsBasis (vecs e) L ℚ) {T : Matrix (Fin r) (Fin ν) ℤ}
    (hT : Sieve.Spans T) : split r (comb e T) = (comb e (hnfTransform T), hnf T) := by
  rw [← comb_hnf e hT]
  exact split_comb_of_mem (hnf_mem_pairs he hT)

variable [Fintype ι] {S : Matrix ι ι ℚ}

/-- PAPER. Lemma 3.3, first sentence, for every lattice `L` in place of `J^♯` (before Definition 33.5); the inverse is
`split`. -/
theorem bijOn_comb [L.IsLattice ℚ] (hr : Fintype.card ι = r) :
    Set.BijOn (fun p => comb p.1 p.2) (pairs L r ν) {Y | Spans Y} := by
  refine ⟨fun p ⟨basis, isHNF⟩ => ?_, injOn_comb, fun Y hY => ?_⟩
  · exact (spans_comb_iff basis).2 (Sieve.spans_iff.2 isHNF.linearIndependent)
  · obtain ⟨e, he⟩ := exists_isBasis (L := L) hr
    lift e to Fin r → L using he.mem
    obtain ⟨T, rfl⟩ := he.exists_comb Y
    have hT : Sieve.Spans T := (spans_comb_iff he).1 hY
    exact ⟨_, hnf_mem_pairs he hT, comb_hnf e hT⟩

theorem split_spec [L.IsLattice ℚ] (hr : Fintype.card ι = r) {Y : Fin ν → L} (hY : Spans Y) :
    split r Y ∈ pairs L r ν ∧ comb (split r Y).1 (split r Y).2 = Y :=
  Function.invFunOn_pos ((bijOn_comb hr).surjOn hY)

theorem injOn_split [L.IsLattice ℚ] (hr : Fintype.card ι = r) : Set.InjOn (split r) {Y : Fin ν → L | Spans Y} :=
  fun _ hY _ hY' same => by rw [← (split_spec hr hY).2, same, (split_spec hr hY').2]

/-- After Definition 3.4: `Tᵀ Gram(B) T` is the Gram matrix of the tuple `B T`. -/
theorem gram_comb (B : Fin r → L) (T : Matrix (Fin r) (Fin ν) ℤ) :
    gramOn S.bilin (vecs (comb B T)) = (ratM T)ᵀ * gramOn S.bilin (vecs B) * ratM T := by
  rw [vecs_comb]
  exact (gramQ_mul _).trans (gramQ_eq ..)

theorem finite_tuples {sStar : ℝ} (hS : S.PosDef) [L.IsLattice ℚ] : (tuples L S sStar ν).Finite := by
  have vecs_injective : Function.Injective (vecs : (Fin ν → L) → _) :=
    fun _ _ same => funext fun j => Subtype.ext (congrFun same j)
  have finite_vecs : {v : Fin ν → ι → ℚ | ∀ j, v j ∈ L ∧ (quad S (v j) : ℚ) ≤ sStar ^ 2}.Finite :=
    Set.Finite.pi' fun _ => finite_short hS L (sStar ^ 2)
  refine (finite_vecs.preimage vecs_injective.injOn).subset ?_
  exact fun Y ⟨_, short⟩ j => ⟨(Y j).2, (sqrt_le_iff.1 (short j)).2⟩

end QL.Pair
