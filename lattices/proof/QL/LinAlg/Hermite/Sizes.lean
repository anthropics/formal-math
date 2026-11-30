/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Hermite.Basic
import QL.Comb.Sums
import QL.LinAlg.Field.Minors
import QL.LinAlg.Gram.Hadamard
import QL.LinAlg.Hermite.Entries
import QL.LinAlg.Matrix.Inverse

/-! # The sizes of a Hermite normal form and of its transformation matrix, in terms of the generators -/

public section

namespace QL

open Matrix Module

variable {ν r a : ℕ} {κ : Type} {T : Matrix (Fin r) (Fin ν) ℤ}

section
variable [Fintype κ] {M : Matrix κ (Fin ν) ℤ}

/-- The Gram determinant of a basis is at most the Hadamard bound for some of the generators. -/
private theorem exists_det_le (h : LinearIndependent ℤ T.row) (e : rowSpan T = rowSpan M) :
    ∃ a : Fin r → κ, a.Injective ∧ (T * Tᵀ).det ≤ ∏ j, ∑ c, M (a j) c ^ 2 := by
  obtain ⟨U, rfl⟩ := span_row_le_iff.1 e.ge
  obtain ⟨V, hV⟩ := span_row_le_iff.1 e.le
  have inverse : V * U = 1 := mul_right_cancel_of_linearIndependent h (by rw [Matrix.mul_assoc, hV, Matrix.one_mul])
  obtain ⟨a, ha⟩ := exists_det_submatrix_ne_zero (linearIndependent_col_of_mul_eq_one inverse)
  have indep := linearIndependent_row_mul (linearIndependent_rows_of_det_ne_zero ha) h
  exact ⟨a, .of_comp (f := (U * T).row) indep.injective, int_det_mul_transpose_le_prod indep (span_row_mul_le ..)⟩

variable {w : κ → ℕ} (hν : ∀ i, (ν : ℤ) ≤ 2 ^ w i) (hM : ∀ i c, |M i c| ≤ 2 ^ w i)
include hν hM

/-- The Gram determinant of the basis is bounded by the sum of the lengths of the generators, … -/
theorem det_mul_transpose_le_sum (h : LinearIndependent ℤ T.row) (e : rowSpan T = rowSpan M) :
    (T * Tᵀ).det ≤ 2 ^ (3 * ∑ i, w i) := by
  classical
  obtain ⟨a, inj, ha⟩ := exists_det_le h e
  have hw : ∑ j, w (a j) ≤ ∑ i, w i := by
    rw [← Finset.sum_image (f := w) inj.injOn]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  calc (T * Tᵀ).det ≤ ∏ j, ∑ c, M (a j) c ^ 2 := ha
    _ ≤ ∏ j, 2 ^ w (a j) * (2 ^ w (a j)) ^ 2 := by
        gcongr with j
        exact (Fin.sum_sq_le_mul (hM _)).trans (by gcongr; exact hν _)
    _ = 2 ^ (3 * ∑ j, w (a j)) := by
        simp only [← pow_mul, ← pow_add, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
    _ ≤ _ := pow_le_pow_right₀ one_le_two (by omega)

/-- … and so are the entries of the Hermite normal form. -/
theorem abs_hnfBasis_le_sum (i : Fin r) (c) : |hnfBasis r (rowSpan M) i c| ≤ 2 ^ (5 * ∑ i, w i) := by
  by_cases full : finrank ℤ (rowSpan M) = r
  case neg => exact hnfBasis_of_ne full ▸ (abs_zero (α := ℤ)).trans_le (by positivity)
  obtain ⟨h, e⟩ := hnfBasis_spec full
  obtain ⟨k⟩ : Nonempty κ := Fintype.card_pos_iff.1 ((full ▸ i.pos :).trans_le (finrank_range_le_card (R := ℤ) M.row))
  have rank : (r : ℤ) ≤ 2 ^ w k :=
    (Int.ofNat_le.2 (full ▸ (Submodule.finrank_le _).trans_eq (finrank_fin_fun ℤ))).trans (hν k)
  have hk : w k ≤ ∑ i, w i := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
  grw [h.abs_apply_le i c, det_mul_transpose_le_sum hν hM h.linearIndependent e, rank, ← pow_add]
  exact pow_le_pow_right₀ one_le_two (by omega)

end

/-- In a pivot column, the coordinate times the pivot is the entry, up to the terms of the earlier rows. -/
private theorem IsHNFWith.mul_pivot {j} (h : IsHNFWith T j) (z : Fin r → ℤ) (l) :
    z l * T l (j l) = (z ᵥ* T) (j l) - ∑ m ∈ Finset.Iio l, z m * T m (j l) := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_insert (f := fun m => z m * T m (j l)) Finset.notMem_Iio_self, Finset.Iio_insert]
  exact Finset.sum_subset (Finset.subset_univ _) fun m _ later => by
    rw [h.zero m _ (h.mono (by simpa using later)), mul_zero]

/-- The coordinates of vectors in a basis in Hermite normal form. -/
theorem abs_le_of_mul_isHNF {U : Matrix κ (Fin r) ℤ} (hT : IsHNF T) (h : ∀ i c, |(U * T) i c| ≤ 2 ^ a) (i l) :
    |U i l| ≤ 2 ^ (r + a) := by
  obtain ⟨j, hj⟩ := hT.exists_with
  suffices key : ∀ l : Fin r, |U i l| ≤ 2 ^ (l : ℕ) * 2 ^ a by
    grw [key, pow_add, l.2]
    exact one_le_two
  intro l
  induction l using WellFoundedLT.induction with | ind l ih => ?_
  have geom : ∑ m ∈ Finset.Iio l, (2 : ℤ) ^ (m : ℕ) = 2 ^ (l : ℕ) - 1 := by
    simpa [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio] using mul_geom_sum (2 : ℤ) l
  refine le_of_mul_le_mul_right ?_ (hj.pos l)
  calc |U i l| * T l (j l) = |(U * T) i (j l) - ∑ m ∈ Finset.Iio l, U i m * T m (j l)| := by
        rw [← abs_of_pos (hj.pos l), ← abs_mul, hj.mul_pivot (U i) l]
        rfl
    _ ≤ 2 ^ a * T l (j l) + ∑ m ∈ Finset.Iio l, 2 ^ (m : ℕ) * 2 ^ a * T l (j l) := by
        grw [abs_sub, Finset.abs_sum_le_sum_abs, h]
        gcongr with m hm
        · exact le_mul_of_one_le_right (by positivity) (hj.pos l)
        · grw [abs_mul, ih m (Finset.mem_Iio.1 hm), hj.abs_le_pivot]
    _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, geom]
        ring

/-- The entries of the transformation matrix. -/
theorem abs_hnfTransform_le {M : Matrix (Fin r) (Fin ν) ℤ} (hM : LinearIndependent ℤ M.row)
    (h : ∀ i c, |M i c| ≤ 2 ^ a) (i l) : |hnfTransform M i l| ≤ 2 ^ (r + a) :=
  abs_le_of_mul_isHNF (isHNF_hnf hM) ((hnfTransform_mul hM).symm ▸ h) i l

end QL
