/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Echelon.Elimination
import QL.LinAlg.Field.Factor

/-! # Elimination computes `perpBasis` and `echelonForm` -/

public section

open Matrix Submodule

variable {K : Type*} [Field K] {D m : ℕ}

namespace QL

open Echelon

private theorem perpBasis_spec (o : List (Fin D → K)) :
    IsReducedList (perpBasis D o) ∧ span K {b | b ∈ perpBasis D o} = (span K {u | u ∈ o}).perp := by
  classical
  exact Classical.epsilon_spec (p := fun B => IsReducedList B ∧ span K {b | b ∈ B} = (span K {u | u ∈ o}).perp)
    ⟨_, isReducedList_orthList o, span_orthList⟩

theorem isReducedList_perpBasis (o : List (Fin D → K)) : IsReducedList (perpBasis D o) := (perpBasis_spec o).1

theorem span_perpBasis (o : List (Fin D → K)) : span K {b | b ∈ perpBasis D o} = (span K {u | u ∈ o}).perp :=
  (perpBasis_spec o).2

theorem perpBasis_eq [DecidableEq K] (o : List (Fin D → K)) : perpBasis D o = orthList D o :=
  (isReducedList_perpBasis o).eq_of_span_eq (isReducedList_orthList o) ((span_perpBasis o).trans span_orthList.symm)

variable (A : Matrix (Fin m) (Fin D) K)

/-- The basis of the row space in reduced row echelon form, then zero rows. -/
private theorem rows_spec [DecidableEq K] :
    (of (padRows m (orthList D (orthList D (List.ofFn A))))).IsReducedRowEchelon ∧
      span K (Set.range (padRows m (orthList D (orthList D (List.ofFn A))))) = span K (Set.range A) := by
  have e : span K {u | u ∈ orthList D (orthList D (List.ofFn A))} = span K (Set.range A) := by
    rw [span_orthList, span_orthList, perp_perp]
    exact congrArg _ (List.setOfPred_mem_ofFn A.row)
  have reduced := isReducedList_orthList (orthList D (List.ofFn A))
  refine ⟨reduced.padRows m, (span_padRows ?_).trans e⟩
  rw [← reduced.finrank_span, e]
  exact (finrank_range_le_card A).trans_eq (Fintype.card_fin m)

private theorem echelonForm_spec :
    (echelonForm A).IsReducedRowEchelon ∧ span K (Set.range (echelonForm A)) = span K (Set.range A) := by
  classical
  exact Classical.epsilon_spec (p := fun R : Matrix (Fin m) (Fin D) K =>
    R.IsReducedRowEchelon ∧ span K (Set.range R) = span K (Set.range A)) ⟨_, rows_spec A⟩

theorem isReducedRowEchelon_echelonForm : (echelonForm A).IsReducedRowEchelon := (echelonForm_spec A).1

theorem span_echelonForm : span K (Set.range (echelonForm A)) = span K (Set.range A) := (echelonForm_spec A).2

theorem echelonForm_eq [DecidableEq K] : echelonForm A = of (padRows m (orthList D (orthList D (List.ofFn A)))) :=
  (echelonForm_spec A).1.eq_of_span_eq (rows_spec A).1 ((echelonForm_spec A).2.trans (rows_spec A).2.symm)

end QL

open QL in
/-- Every subspace of `K^D` is spanned by the rows of exactly one square matrix in reduced row echelon form. -/
theorem Submodule.existsUnique_isReducedRowEchelon (S : Submodule K (Fin D → K)) :
    ∃! A : Matrix (Fin D) (Fin D) K, A.IsReducedRowEchelon ∧ span K (Set.range A) = S := by
  obtain ⟨P, hP⟩ := S.exists_matrix_proj
  have e : span K (Set.range (echelonForm Pᵀ)) = S :=
    (span_echelonForm _).trans ((range_mulVecLin P).symm.trans hP.range)
  exact ⟨_, ⟨isReducedRowEchelon_echelonForm _, e⟩, fun B hB =>
    hB.1.eq_of_span_eq (isReducedRowEchelon_echelonForm _) (hB.2.trans e.symm)⟩
