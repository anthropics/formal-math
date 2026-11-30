/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Smith.Square
public import QL.LinAlg.Canonical.Relations
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import QL.LinAlg.Form.Inner
import QL.LinAlg.Gram.Hadamard

/-! # Smith normal forms (a method of this library for the task that P01 Section A.1 cites from [Sto00])

A matrix of any shape and rank is first brought to a nonsingular square block. -/

public section

namespace QL

open Matrix Module

variable {r ν n : ℕ}

namespace Smith

/-- The rectangular unit matrix. -/
@[expose] def rectOne (r ν : ℕ) : Matrix (Fin r) (Fin ν) ℤ := (1 : Matrix ℕ ℕ ℤ).submatrix (↑) (↑)

/-- The matrix `U` in the upper left corner of a unit matrix. -/
@[expose] def corner (r : ℕ) (U : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin r) (Fin r) ℤ :=
  rectOne r n * (U - 1) * rectOne n r + 1

/-- The invertible matrix in the Hermite normal form of `[A | 1]`. -/
@[expose] noncomputable def outer (A : Matrix (Fin r) (Fin ν) ℤ) : Matrix (Fin r) (Fin r) ℤ := hnfTransform (withOne A)

/-- The first `n` rows of the left block of the Hermite normal form of `[A | 1]`. -/
@[expose] noncomputable def top (n : ℕ) (A : Matrix (Fin r) (Fin ν) ℤ) : Matrix (Fin n) (Fin ν) ℤ :=
  rectOne n r * (hnf (withOne A)).submatrix id (Fin.castAdd r)

/-- The nonsingular block. -/
@[expose] noncomputable def block (n : ℕ) (A : Matrix (Fin r) (Fin ν) ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  (top n (top n A)ᵀ)ᵀ

theorem transpose_rectOne : (rectOne r ν)ᵀ = rectOne ν r := by simp [rectOne]

private theorem rectOne_eq_one : rectOne r r = 1 := submatrix_one _ Fin.val_injective

private theorem rectOne_mul_apply {κ : Type} (X : Matrix (Fin n) κ ℤ) (i : Fin r) (j) :
    (rectOne r n * X) i j = if h : i.1 < n then X ⟨i, h⟩ j else 0 := by
  rw [mul_apply]
  split
  · next h =>
    rw [Finset.sum_eq_single_of_mem ⟨i, h⟩ (Finset.mem_univ _) fun l _ hl => ?_] <;> simp [rectOne, one_apply]
    grind
  · exact Finset.sum_eq_zero fun l _ => by simp [rectOne, one_apply]; grind

private theorem rectOne_mul_rectOne (h : n ≤ r) : rectOne n r * rectOne r n = 1 := by
  ext i j
  rw [rectOne_mul_apply]
  simp [i.2.trans_le h, rectOne, one_apply, Fin.ext_iff]

private theorem corner_mul_rectOne (h : n ≤ r) (U : Matrix (Fin n) (Fin n) ℤ) :
    corner r U * rectOne r n = rectOne r n * U := by
  simp [corner, Matrix.add_mul, Matrix.mul_assoc, rectOne_mul_rectOne h, Matrix.mul_sub]

private theorem rectOne_mul_corner (h : n ≤ r) (U : Matrix (Fin n) (Fin n) ℤ) :
    rectOne n r * corner r U = U * rectOne n r := by
  simp [corner, Matrix.mul_add, ← Matrix.mul_assoc, rectOne_mul_rectOne h, Matrix.sub_mul]

private theorem isUnit_corner (h : n ≤ r) {U : Matrix (Fin n) (Fin n) ℤ} (hU : IsUnit U.det) :
    IsUnit (corner r U).det := by
  refine isUnit_det_of_right_inverse (B := corner r U⁻¹) ?_
  nth_rw 2 [corner]
  rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc, corner_mul_rectOne h, Matrix.mul_assoc _ U,
    Matrix.mul_sub, mul_nonsing_inv U hU]
  simp only [corner, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one]; abel

/-- The first rows of the left block of a Hermite normal form, up to a row that is not zero there. -/
private theorem isHNF_head {T : Matrix (Fin r) (Fin (ν + r)) ℤ} (h : IsHNF T) (le : n ≤ r)
    (ne : ∀ i : Fin n, ∃ l j, i.castLE le ≤ l ∧ T l (.castAdd r j) ≠ 0) :
    IsHNF (T.submatrix (Fin.castLE le) (Fin.castAdd r)) := by
  obtain ⟨p, hp⟩ := h.exists_with
  refine (hp.head le (Nat.le_add_right ..) fun i => ?_).isHNF
  obtain ⟨l, j, later, ne⟩ := ne i
  exact Nat.lt_of_le_of_lt ((hp.mono.monotone later).trans (hp.pivot_le ne)) j.2

/-- The rows of the left block from the rank on are zero. -/
private theorem outer_mul (A : Matrix (Fin r) (Fin ν) ℤ) (h : finrank ℤ (rowSpan A) ≤ n) :
    outer A * (rectOne r n * top n A) = A := by
  have indep := linearIndependent_withOne A
  set H := (hnf (withOne A)).submatrix id (Fin.castAdd r) with hH
  have factor : outer A * H = A := by
    ext i j; exact (congrFun₂ (hnfTransform_mul indep) i (.castAdd r j)).trans (Fin.append_left ..)
  have same_span : rowSpan H = rowSpan A := factor ▸ (span_row_mul_of_isUnit (isUnit_det_hnfTransform indep) H).symm
  refine (congrArg _ (Matrix.ext fun i j => ?_)).trans factor
  rw [top, rectOne_mul_apply]
  split
  · simp [rectOne_mul_apply, hH]
  next hi =>
  by_contra! ne
  have head : IsHNF (H.submatrix (Fin.castLE i.2) id) :=
    isHNF_head (isHNF_hnf indep) i.2 fun l => ⟨i, j, Nat.le_of_lt_succ l.2, ne.symm⟩
  have head_le : rowSpan (H.submatrix (Fin.castLE i.2) id) ≤ rowSpan A :=
    same_span ▸ Submodule.span_mono (Set.range_subset_iff.2 fun _ => ⟨_, rfl⟩)
  have rank_le := head.finrank_rowSpan.ge.trans (Submodule.finrank_mono head_le)
  omega

end Smith

open Smith in
/-- The Smith normal form `S` of `A` with invertible matrices `U`, `V` such that `A = U S V`. -/
@[expose] noncomputable def smith (A : Matrix (Fin r) (Fin ν) ℤ) : Triple r ν :=
  let n := finrank ℤ (rowSpan A)
  let s := square (block n A)
  (outer A * corner r s.1, rectOne r n * s.2.1 * rectOne n ν, corner ν s.2.2 * (outer (top n A)ᵀ)ᵀ)

namespace Smith

variable (A : Matrix (Fin r) (Fin ν) ℤ)

private theorem rank_le : finrank ℤ (rowSpan A) ≤ r ∧ finrank ℤ (rowSpan A) ≤ ν :=
  ⟨(finrank_range_le_card A.row).trans_eq (Fintype.card_fin r), by simpa using (rowSpan A).finrank_le⟩

private theorem top_eq : top n A = block n A * rectOne n ν * (outer (top n A)ᵀ)ᵀ := by
  have factor := congrArg transpose (outer_mul (n := n) (top n A)ᵀ (rank_le _).2)
  rw [transpose_mul, transpose_mul, transpose_rectOne, transpose_transpose] at factor
  exact factor.symm

theorem rowSpan_top : rowSpan (top (finrank ℤ (rowSpan A)) A) = rowSpan A := by
  have padded := (span_row_mul_of_isUnit (isUnit_det_hnfTransform (linearIndependent_withOne A)) _).symm.trans
    (congrArg rowSpan (outer_mul A le_rfl))
  refine le_antisymm (le_trans ?_ padded.le) (padded.ge.trans (span_row_mul_le ..))
  conv_lhs => rw [← Matrix.one_mul (top _ A), ← rectOne_mul_rectOne (rank_le A).1, Matrix.mul_assoc]
  exact span_row_mul_le ..

theorem linearIndependent_top : LinearIndependent ℤ (top (finrank ℤ (rowSpan A)) A).row :=
  linearIndependent_iff_card_le_finrank_span.2
    ((Fintype.card_fin _).trans_le (Submodule.finrank_mono (rowSpan_top A).ge))

theorem det_block_ne_zero : (block (finrank ℤ (rowSpan A)) A).det ≠ 0 := by
  have indep := linearIndependent_top A
  rw [top_eq, Matrix.mul_assoc, ← comb_row] at indep
  exact det_ne_zero_of_linearIndependent_comb indep

theorem isHNF_top (h : LinearIndependent ℤ (top n A).row) : IsHNF (top n A) := by
  have lt (i : Fin n) : i.1 < r := by
    by_contra c
    exact h.ne_zero i (funext fun j => (rectOne_mul_apply ..).trans (dite_eq_right c))
  have entry (i j) : top n A i j = hnf (withOne A) ⟨i, lt i⟩ (.castAdd r j) :=
    (rectOne_mul_apply ..).trans (dite_eq_left (lt i))
  have le : n ≤ r := not_lt.1 fun a => (lt ⟨r, a⟩).false
  exact (Matrix.ext entry : top n A = _) ▸ isHNF_head (isHNF_hnf (linearIndependent_withOne A)) le fun i =>
    (Function.ne_iff.1 (h.ne_zero i)).elim fun j ne => ⟨_, j, le_rfl, entry i j ▸ ne⟩

/-- The Gram determinant of the lattice spanned by the rows of `A`. -/
@[expose] noncomputable def gramDet : ℤ := (top (finrank ℤ (rowSpan A)) A * (top (finrank ℤ (rowSpan A)) A)ᵀ).det

theorem sq_det_block_le : (block (finrank ℤ (rowSpan A)) A).det ^ 2 ≤ gramDet A := by
  have pos : gramDet A ≠ 0 := det_mul_transpose_ne_zero.2 (linearIndependent_top A)
  unfold gramDet at pos ⊢
  generalize finrank ℤ (rowSpan A) = n at pos ⊢
  set W := rectOne n ν * (outer (top n A)ᵀ)ᵀ
  have gram : (top n A * (top n A)ᵀ).det = (block n A).det ^ 2 * (W * Wᵀ).det := by
    rw [top_eq, Matrix.mul_assoc (block n A), det_mul_mul_transpose]
  rw [gram] at pos ⊢
  exact le_mul_of_one_le_right (sq_nonneg _)
    (W.int_det_mul_transpose_mem_Icc.1.lt_of_ne' (right_ne_zero_of_mul pos))

theorem gramDet_eq_sq_det {A : Matrix (Fin r) (Fin r) ℤ} (h : A.det ≠ 0) : gramDet A = A.det ^ 2 := by
  have dets := congrArg det (outer_mul A le_rfl)
  unfold gramDet
  generalize hn : finrank ℤ (rowSpan A) = n at dets
  obtain rfl : n = r :=
    hn.symm.trans ((finrank_span_eq_card (linearIndependent_rows_of_det_ne_zero h)).trans (Fintype.card_fin r))
  rw [det_mul, rectOne_eq_one, Matrix.one_mul] at dets
  rw [det_mul, det_transpose, ← dets, mul_pow, sq, sq, outer,
    Int.isUnit_mul_self (isUnit_det_hnfTransform (linearIndependent_withOne A)), one_mul]

end Smith

open Smith in
/-- Existence of Smith normal forms, for the matrices that the algorithm computes. -/
theorem smith_spec (A : Matrix (Fin r) (Fin ν) ℤ) : (smithTask r ν).IsSolution A (smith A) := by
  obtain ⟨hU, hS, hV, e⟩ := square_spec (det_block_ne_zero A)
  obtain ⟨hr, hν⟩ := rank_le A
  have outer_unit {r ν} (A : Matrix (Fin r) (Fin ν) ℤ) : IsUnit (outer A).det :=
    isUnit_det_hnfTransform (linearIndependent_withOne A)
  have factor := outer_mul A le_rfl
  rw [top_eq, ← e] at factor
  dsimp only [smith, smithTask]
  generalize finrank ℤ (rowSpan A) = n at *
  generalize square (block n A) = s at *
  have entry (i j) : (rectOne r n * s.2.1 * rectOne n ν) i j = if h : i.1 < n ∧ j.1 < n then s.2.1 ⟨i, h.1⟩ ⟨j, h.2⟩
      else 0 := by
    rw [← transpose_apply (_ * rectOne n ν) j i, transpose_mul, transpose_rectOne, rectOne_mul_apply]
    simp only [transpose_apply, rectOne_mul_apply]; grind
  refine ⟨by simp [outer_unit, isUnit_corner hr hU], ⟨fun i j e => ?_, fun i j => ?_, fun i j i' j' e e' le => ?_⟩,
    by simp [outer_unit, isUnit_corner hν hV], .trans ?_ factor⟩
  · rw [entry]
    split
    exacts [hS.zero _ _ e, rfl]
  · rw [entry]
    split
    exacts [hS.nonneg _ _, le_rfl]
  · rw [entry i' j']
    split
    · rw [entry, dite_eq_left (by simp only [Fin.le_def] at le; omega)]; exact hS.dvd _ _ _ _ e e' le
    · exact dvd_zero _
  · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (corner r _), corner_mul_rectOne hr,
      ← Matrix.mul_assoc (rectOne n ν), rectOne_mul_corner hν]

noncomputable instance : (smithTask r ν).Method := ⟨smith, fun A _ => smith_spec A⟩

theorem run_smithTask (A : Matrix (Fin r) (Fin ν) ℤ) : (smithTask r ν).run A = smith A := rfl

end QL
