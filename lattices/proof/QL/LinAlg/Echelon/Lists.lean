/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Echelon
public import QL.LinAlg.Echelon.Basic
public import QL.LinAlg.Span.Lists

/-! # Lists of vectors in reduced row echelon form -/

public section

namespace QL.IsReducedList

open Matrix Submodule

variable {K ι : Type*} [Field K] [LinearOrder ι] {L L' : List (ι → K)} (h : IsReducedList L)
include h

/-- Zero rows may follow. -/
theorem padRows (m : ℕ) : (of (padRows m L)).IsReducedRowEchelon := by
  have lead {i : Fin m} {c} (e : (of (QL.padRows m L)).IsLeadingEntry i c) :
      ∃ hi : i < L.length, (of L.get).IsLeadingEntry ⟨i, hi⟩ c := by
    have hi : i < L.length := not_le.1 fun le => e.row_ne_zero (padRows_of_le le)
    exact ⟨hi, by simpa only [IsLeadingEntry, of_apply, padRows_of_lt hi] using e⟩
  refine ⟨fun i k lt j hj => ?_, fun i c e => ?_, fun i k c lt e => ?_⟩
  · rcases lt_or_ge k.1 L.length with hk | hk
    · have hi := (Fin.lt_def.1 lt).trans hk
      simp only [of_apply, padRows_of_lt hi, padRows_of_lt hk] at hj ⊢
      exact h.echelon.isRowEchelon (i₁ := ⟨i, hi⟩) (i₂ := ⟨k, hk⟩) lt hj
    · exact congrFun (padRows_of_le hk) j
  · obtain ⟨hi, e⟩ := lead e
    exact (congrFun (padRows_of_lt hi) c).trans (h.echelon.eq_one e)
  · obtain ⟨hk, e⟩ := lead e
    have hi := (Fin.lt_def.1 lt).trans hk
    exact (congrFun (padRows_of_lt hi) c).trans (h.echelon.eq_zero (i₁ := ⟨i, hi⟩) lt e)

variable [WellFoundedLT ι]

theorem linearIndependent : LinearIndependent K L.get :=
  h.echelon.isRowEchelon.linearIndependent fun k => ne_of_mem_of_not_mem (List.get_mem _ k) h.zero_notMem

theorem length_le [Fintype ι] : L.length ≤ Fintype.card ι := by simpa using h.linearIndependent.fintype_card_le_finrank

theorem finrank_span : Module.finrank K (span K {u | u ∈ L}) = L.length := by
  rw [← Set.range_list_get, finrank_span_eq_card h.linearIndependent, Fintype.card_fin]

theorem eq_of_span_eq (h' : IsReducedList L') (e : span K {u | u ∈ L} = span K {u | u ∈ L'}) : L = L' := by
  have len : L.length = L'.length := by rw [← h.finrank_span, e, h'.finrank_span]
  have padded := (h.padRows L.length).eq_of_span_eq (h'.padRows _)
    ((span_padRows le_rfl).trans (e.trans (span_padRows len.ge).symm))
  exact List.ext_get len fun i hi hi' =>
    (padRows_of_lt (i := ⟨i, hi⟩) hi).symm.trans ((congrFun padded ⟨i, hi⟩).trans (padRows_of_lt hi'))

end QL.IsReducedList
