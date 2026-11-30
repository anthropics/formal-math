/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Span.Rows
public import QL.LinAlg.Integer.Basis
public import QL.LinAlg.Integer.Rows
public import QL.Comb.Tuples
public import QL.LinAlg.Hermite.Ring
import QL.LinAlg.Hermite.Algorithm
import QL.LinAlg.Echelon.Basic
import QL.LinAlg.Form.Inner

/-! # Hermite normal forms (P01 Definition 3.2, and the facts cited from [Sto00] in Sections 3, A.1 and C.1)

Vectors are rows. The Hermite normal form of a subgroup of `ℤ^ν` exists and is unique; `hnfBasis` names it. -/

public section

namespace QL

open Matrix Module

variable {r ν : ℕ} {T T' : Matrix (Fin r) (Fin ν) ℤ} {j j' : Fin r → Fin ν}

/-- A nonzero element of the row span has an entry in a pivot column that is not smaller than the pivot. -/
private theorem IsHNFWith.exists_pivot_le (h : IsHNFWith T j) {x : Fin ν → ℤ} (hx : x ∈ rowSpan T) (ne : x ≠ 0) :
    ∃ l, T l (j l) ≤ |x (j l)| := by
  obtain ⟨c, hc⟩ := exists_leadsAt ne
  obtain ⟨l, lead, dvd⟩ := h.isRowEchelon.exists_pivot hx hc
  obtain rfl := (h.isLeadingEntry l).unique lead
  exact ⟨l, Int.le_of_dvd (abs_pos.2 hc.2) ((dvd_abs ..).2 dvd)⟩

theorem IsHNF.linearIndependent (h : IsHNF T) : LinearIndependent ℤ T.row :=
  h.exists_with.elim fun _ h => h.isRowEchelon.linearIndependent fun i => (h.isLeadingEntry i).row_ne_zero

theorem IsHNF.finrank_rowSpan (h : IsHNF T) : finrank ℤ (rowSpan T) = r :=
  (finrank_span_eq_card h.linearIndependent).trans (Fintype.card_fin r)

/-- The pivot columns form a regular matrix, whose entries are bounded by vectors with one pivot coordinate. -/
theorem IsHNF.exists_pivots (h : IsHNF T) : ∃ j : Fin r → Fin ν, (T.submatrix id j).det ≠ 0 ∧
    ∀ q : ℤ, q ≠ 0 → (∀ l, ∃ x ∈ rowSpan T, x ∘ j = Pi.single l q) → ∀ i l, |T i (j l)| ≤ |q| := by
  obtain ⟨j, h⟩ := h.exists_with
  refine ⟨j, h.minor_pos.ne', fun q hq units i l => ?_⟩
  obtain ⟨x, hx, e⟩ := units l
  have value (k) : x (j k) = Pi.single (M := fun _ => ℤ) l q k := congrFun e k
  obtain ⟨k, le⟩ := h.exists_pivot_le hx fun zero => hq (by simpa [zero] using (value l).symm)
  obtain rfl : k = l := by_contra fun ne => (h.pos k).not_ge (by simpa [value, ne] using le)
  exact (h.abs_le_pivot i k).trans (by simpa [value] using le)

/-- Uniqueness. -/
theorem IsHNF.eq_of_rowSpan_eq (h : IsHNF T) (h' : IsHNF T') (e : rowSpan T = rowSpan T') : T = T' := by
  obtain ⟨j, h⟩ := h.exists_with
  obtain ⟨j', h'⟩ := h'.exists_with
  refine h.isRowEchelon.eq_of_span_eq h'.isRowEchelon e fun i l c lead lead' dvd dvd' => by_contra fun ne => ?_
  have le := Int.le_of_dvd (abs_sub_pos.2 ne) ((dvd_abs ..).2 dvd)
  have le' := Int.le_of_dvd (abs_sub_pos.2 ne) ((dvd_abs ..).2 dvd')
  have column := (h.isLeadingEntry l).unique lead
  have column' := (h'.isLeadingEntry l).unique lead'
  rcases lt_trichotomy i l with lt | rfl | lt
  · have reduced := column ▸ h.above l i lt
    have reduced' := column' ▸ h'.above l i lt
    grind
  · have pos := column ▸ h.pos i
    have pos' := column' ▸ h'.pos i
    grind
  · exact ne ((h.zero i c (column ▸ h.mono lt)).trans (h'.zero i c (column' ▸ h'.mono lt)).symm)

/-- Existence: the algorithm computes it from a list of generators. -/
theorem exists_isHNF {P : Submodule ℤ (Fin ν → ℤ)} (hP : finrank ℤ P = r) :
    ∃ T : Matrix (Fin r) (Fin ν) ℤ, IsHNF T ∧ rowSpan T = P := by
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian P
  obtain ⟨h, e⟩ := Hnf.isHNF_padded s.toList
  simp only [Finset.mem_toList, Finset.setOfPred_mem] at e
  obtain rfl : (Hnf.pivots (Hnf.padded s.toList)).length = r := by rw [← hP, ← h.finrank_rowSpan, e]
  exact ⟨_, h, e⟩

theorem hnfBasis_spec {P : Submodule ℤ (Fin ν → ℤ)} (hP : finrank ℤ P = r) :
    IsHNF (hnfBasis r P) ∧ rowSpan (hnfBasis r P) = P := by
  rw [hnfBasis, dite_eq_left (exists_isHNF hP)]
  exact (exists_isHNF hP).choose_spec

theorem hnfBasis_of_ne {P : Submodule ℤ (Fin ν → ℤ)} (hP : finrank ℤ P ≠ r) : hnfBasis r P = 0 :=
  dite_eq_right fun ⟨_, h, e⟩ => hP (e ▸ h.finrank_rowSpan)

/-- The Hermite normal form, for any claimed rank. -/
theorem hnfBasis_eq (X : Submodule ℤ (Fin ν → ℤ)) (r : ℕ) : hnfBasis r X =
    if finrank ℤ X = r then of (padRows r (List.ofFn (hnfBasis (finrank ℤ X) X).row)) else 0 := by
  split_ifs with e
  · subst e
    exact (padRows_ofFn _).symm
  · exact hnfBasis_of_ne e

theorem IsHNF.hnfBasis_rowSpan (h : IsHNF T) : hnfBasis r (rowSpan T) = T := by
  obtain ⟨h', e⟩ := hnfBasis_spec h.finrank_rowSpan
  exact h'.eq_of_rowSpan_eq h e

variable {M : Matrix (Fin r) (Fin ν) ℤ}

private theorem hnf_spec (hM : LinearIndependent ℤ M.row) : IsHNF (hnf M) ∧ rowSpan (hnf M) = rowSpan M :=
  hnfBasis_spec ((finrank_span_eq_card hM).trans (Fintype.card_fin r))

theorem isHNF_hnf (hM : LinearIndependent ℤ M.row) : IsHNF (hnf M) := (hnf_spec hM).1

theorem rowSpan_hnf (hM : LinearIndependent ℤ M.row) : rowSpan (hnf M) = rowSpan M := (hnf_spec hM).2

/-- The product `A = U hnf(A)`. -/
theorem hnfTransform_mul (hM : LinearIndependent ℤ M.row) : hnfTransform M * hnf M = M := by
  have h := (span_row_le_iff.1 (rowSpan_hnf hM).ge).imp fun _ => Eq.symm
  rw [hnfTransform, dite_eq_left h]
  exact h.choose_spec.symm

theorem isUnit_det_hnfTransform (hM : LinearIndependent ℤ M.row) : IsUnit (hnfTransform M).det := by
  obtain ⟨U, hU, e⟩ := exists_isUnit_mul_eq hM (rowSpan_hnf hM).symm
  rwa [mul_right_cancel_of_linearIndependent (isHNF_hnf hM).linearIndependent ((hnfTransform_mul hM).trans e.symm)]

/-- The transformation matrix by Cramer's rule. -/
theorem hnfTransform_eq {r : ℕ} {M : Matrix (Fin r) (Fin ν) ℤ} (hM : LinearIndependent ℤ M.row) : hnfTransform M =
    (M * (hnf M)ᵀ * (hnf M * (hnf M)ᵀ).adjugate).map (· / (hnf M * (hnf M)ᵀ).det) := by
  have h0 := det_mul_transpose_ne_zero.2 (isHNF_hnf hM).linearIndependent
  have : M * (hnf M)ᵀ * (hnf M * (hnf M)ᵀ).adjugate = (hnf M * (hnf M)ᵀ).det • hnfTransform M := by
    nth_rw 1 [← hnfTransform_mul hM]
    rw [Matrix.mul_assoc _ (hnf M), Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
  ext
  rw [this, map_apply, Matrix.smul_apply, smul_eq_mul, Int.mul_ediv_cancel_left _ h0]

/-- For `M = U T` with `U` invertible and `T` in Hermite normal form, `T` and `U` are those of `M` (P01, after
Definition 3.2): the product is unique. -/
theorem hnf_mul {U : Matrix (Fin r) (Fin r) ℤ} (hU : IsUnit U.det) (hT : IsHNF T) :
    hnf (U * T) = T ∧ hnfTransform (U * T) = U := by
  have form_eq : hnf (U * T) = T := (congrArg _ (span_row_mul_of_isUnit hU T)).trans hT.hnfBasis_rowSpan
  exact ⟨form_eq, mul_right_cancel_of_linearIndependent hT.linearIndependent ((congrArg (_ * ·) form_eq.symm).trans
    (hnfTransform_mul (linearIndependent_row_mul_of_isUnit hU hT.linearIndependent)))⟩

theorem IsHNF.smul (h : IsHNF T) {c : ℤ} (hc : 0 < c) : IsHNF (c • T) :=
  h.exists_with.elim fun _ h => ((IsHNFWith.smul_iff hc).2 h).isHNF

/-! ## Subgroups that contain `q ℤ^ν` -/

section Qary

variable {q : ℤ} {P : Submodule ℤ (Fin ν → ℤ)}

theorem hnfBasis_spec_of_smul_mem (hq : q ≠ 0) (hP : ∀ z, q • z ∈ P) :
    IsHNF (hnfBasis ν P) ∧ rowSpan (hnfBasis ν P) = P := by
  refine hnfBasis_spec ((P.finrank_le.trans_eq (finrank_fin_fun ℤ)).antisymm ?_)
  have inj : Function.Injective ((LinearMap.lsmul ℤ _ q).codRestrict P hP) := fun x y e =>
    smul_right_injective _ hq (congrArg Subtype.val e)
  exact (finrank_fin_fun ℤ).ge.trans (LinearMap.finrank_le_finrank_of_injective inj)

/-- P01, proof of Proposition 30.4 (b): if `q ℤ^ν` lies in the row span, then every column has a pivot, and the pivots
divide `q` … -/
theorem IsHNFWith.pivot_dvd (h : IsHNFWith T j) (hq : q ≠ 0) (hT : ∀ z, q • z ∈ rowSpan T) (k) :
    ∃ l, j l = k ∧ T l k ∣ q := by
  obtain ⟨l, lead, dvd⟩ := h.isRowEchelon.exists_pivot (hT (Pi.single k 1)) (c := k)
    ⟨fun _ lt => by simp [lt.ne], by simpa⟩
  exact ⟨l, (h.isLeadingEntry l).unique lead, by simpa using dvd⟩

/-- … hence all entries lie between `0` and `q`. -/
theorem IsHNF.entry_mem (h : IsHNF T) (hq : 0 < q) (hT : ∀ z, q • z ∈ rowSpan T) (a k) :
    T a k ∈ Set.Icc 0 q := by
  obtain ⟨j, h⟩ := h.exists_with
  obtain ⟨l, rfl, hl⟩ := h.pivot_dvd hq.ne' hT k
  exact (h.le_pivot a l).imp_right fun le => le.trans (Int.le_of_dvd hq hl)

end Qary

/-! ## Square matrices -/

section Square

variable {T : Matrix (Fin r) (Fin r) ℤ}

/-- A square matrix is in Hermite normal form if and only if it is so with the diagonal as pivots. -/
theorem isHNF_iff_id : IsHNF T ↔ IsHNFWith T id := by
  refine ⟨fun h => ?_, IsHNFWith.isHNF⟩
  obtain ⟨j, h⟩ := h.exists_with
  obtain rfl : j = id := funext fun i => h.mono.apply_le.antisymm h.mono.le_apply
  exact h

theorem isHNF_one : IsHNF (1 : Matrix (Fin r) (Fin r) ℤ) :=
  ⟨id, strictMono_id, fun i => ⟨fun _ lt => one_apply_ne' lt.ne, one_pos.trans_eq (one_apply_eq i).symm,
    fun _ lt => ⟨(one_apply_ne lt.ne).ge, (one_apply_ne lt.ne).trans_lt (one_pos.trans_eq (one_apply_eq i).symm)⟩⟩⟩

theorem IsHNF.det_eq_prod (h : IsHNF T) : T.det = ∏ i, T i i := (isHNF_iff_id.1 h).prod_pivot.symm

theorem IsHNF.det_pos (h : IsHNF T) : 0 < T.det := (isHNF_iff_id.1 h).minor_pos

theorem det_hnf {A : Matrix (Fin r) (Fin r) ℤ} (h : A.det ≠ 0) : (hnf A).det = |A.det| := by
  have ind := linearIndependent_rows_of_det_ne_zero h
  conv_rhs => rw [← hnfTransform_mul ind, det_mul, abs_mul, Int.isUnit_iff_abs_eq.1 (isUnit_det_hnfTransform ind),
    one_mul, abs_of_pos (isHNF_hnf ind).det_pos]

theorem IsHNF.reduceByRows_spec (h : IsHNF T) (y : Fin r → ℤ) :
    (∀ i, 0 ≤ reduceByRows T y i ∧ reduceByRows T y i < T i i) ∧ y - reduceByRows T y ∈ rowSpan T :=
  have h := isHNF_iff_id.1 h
  have echelon : Hnf.IsEchelon T := ⟨fun _ _ => h.zero _ _, fun i => (h.pos i).le, fun i e => absurd e (h.pos i).ne'⟩
  have ⟨mem, _, _, reduced⟩ := echelon.foldl_reduce (List.pairwise_lt_finRange r) y _ rfl
  ⟨fun i => reduced i (List.mem_finRange i) (h.pos i).ne', Submodule.span_mono (Set.image_subset_range ..) mem⟩

/-- Every class modulo the rows has exactly one element with `0 ≤ cᵢ < τᵢ` (P01, after Definition 3.4). -/
theorem IsHNF.existsUnique_rep (h : IsHNF T) (x : Fin r → ℤ) :
    ∃! c : Fin r → ℤ, (∀ i, 0 ≤ c i ∧ c i < T i i) ∧ x - c ∈ rowSpan T := by
  refine existsUnique_of_exists_of_unique ⟨_, h.reduceByRows_spec x⟩ fun c c' ⟨hc, hx⟩ ⟨hc', hx'⟩ => ?_
  refine sub_eq_zero.1 (by_contra fun h0 => ?_)
  obtain ⟨l, hl⟩ := (isHNF_iff_id.1 h).exists_pivot_le (by simpa using sub_mem hx' hx) h0
  have reduced := hc l
  have reduced' := hc' l
  simp only [id, Pi.sub_apply] at hl
  grind

end Square

end QL
