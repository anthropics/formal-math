/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Number.Subspaces
public import QL.Comb.Enum
public import Mathlib.LinearAlgebra.Dimension.Constructions
import QL.Comb.List.Family
import QL.LinAlg.Field.KeepIndep

/-! # The greedy choice of independent vectors -/

public section

namespace QL

open Module Submodule

variable {K V κ : Type} [Field K] [AddCommGroup V] [Module K V] [DecidableEq κ] [Enumeration κ] (v : κ → V)

private theorem coe_indepRows : (indepRows K v : Set κ) = {k | k ∈ keepIndep K v Enumeration.list} :=
  List.coe_toFinset _

theorem linearIndepOn_indepRows : LinearIndepOn K v (indepRows K v) :=
  coe_indepRows (K := K) v ▸ linearIndepOn_keepIndep

theorem span_indepRows : span K (v '' indepRows K v) = span K (Set.range v) := by
  simp [coe_indepRows, span_keepIndep]

theorem mem_indepRows {j : κ} :
    j ∈ indepRows K v ↔
      v j ∉ span K (v '' {k | (Enumeration.list : List κ).idxOf k < (Enumeration.list : List κ).idxOf j}) := by
  obtain ⟨u, w, e⟩ := List.append_of_mem (Enumeration.complete j)
  have nodup : (u ++ j :: w).Nodup := e ▸ Enumeration.nodup
  have before : {k | (u ++ j :: w).idxOf k < (u ++ j :: w).idxOf j} = {k | k ∈ u} := by
    ext k
    have : j ∉ u := by grind
    by_cases hk : k ∈ u <;> simp [List.idxOf_append, List.idxOf_lt_length_iff, *]
  rw [← Finset.mem_coe, coe_indepRows, e, before]
  exact mem_keepIndep nodup

theorem mem_indepRows_fin {n : ℕ} (v : Fin n → V) {j : Fin n} : j ∈ indepRows K v ↔ v j ∉ span K (v '' Set.Iio j) := by
  rw [mem_indepRows]
  simp [Enumeration.list, Set.Iio]

/-- The chosen vectors before `i` span what all vectors before `i` span. -/
theorem span_indepRows_inter_Iio {n : ℕ} (v : Fin n → V) (i : Fin n) :
    span K (v '' (indepRows K v ∩ Set.Iio i)) = span K (v '' Set.Iio i) := by
  have before : {k | k ∈ (List.finRange n).take i} = Set.Iio i := by
    rw [← List.ofFn_id, List.setOfPred_mem_take_ofFn, Set.image_id]
    rfl
  refine (span_mono (Set.image_mono Set.inter_subset_right)).antisymm ?_
  rw [← before, ← span_keepIndep]
  exact span_mono (Set.image_mono fun k hk =>
    ⟨List.mem_toFinset.2 ((keepIndep_prefix (List.take_prefix ..)).subset hk), keepIndep_sublist.subset hk⟩)

theorem card_indepRows : (indepRows K v).card = finrank K (span K (Set.range v)) := by
  rw [← span_indepRows, Set.image_eq_range, finrank_span_eq_card (linearIndepOn_indepRows v)]
  simp

theorem enum_card_indepRows : Enumeration.card {j // j ∈ indepRows K v} = finrank K (span K (Set.range v)) := by
  rw [Enumeration.card_eq, Fintype.card_coe, card_indepRows]

variable (K) in
/-- The indices chosen greedily, in their order. -/
@[expose] noncomputable def indepIdx (a : Fin (finrank K (span K (Set.range v)))) : κ :=
  (Enumeration.equiv {j // j ∈ indepRows K v} (a.cast (enum_card_indepRows v).symm)).1

theorem range_indepIdx : Set.range (indepIdx K v) = indepRows K v := by
  ext j
  exact ⟨fun ⟨a, h⟩ => h ▸ Subtype.prop _,
    fun h => ⟨((Enumeration.equiv _).symm ⟨j, h⟩).cast (enum_card_indepRows v), by simp [indepIdx]⟩⟩

theorem strictMono_indepIdx {n : ℕ} (v : Fin n → V) : StrictMono (indepIdx K v) := by
  have sorted : (Enumeration.list : List {j // j ∈ indepRows K v}).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filterMap _ (by grind [Subtype.mk_lt_mk])
  exact fun a b lt => sorted.rel_get_of_lt lt

theorem linearIndependent_indepIdx : LinearIndependent K (v ∘ indepIdx K v) :=
  (linearIndepOn_indepRows v).comp _ ((Enumeration.equiv _).injective.comp (Fin.cast_injective _))

theorem span_indepIdx : span K (Set.range (v ∘ indepIdx K v)) = span K (Set.range v) := by
  rw [Set.range_comp, range_indepIdx, span_indepRows]

end QL
