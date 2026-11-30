/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enum
public import QL.Tactic.Small

/-! # Index types with a fixed order of their elements -/

public section

namespace QL.Enumeration

/-- Any list that contains every element, with the repetitions removed. -/
@[expose, reducible] def ofList {α : Type} [DecidableEq α] (l : List α) (h : ∀ a, a ∈ l) : Enumeration α :=
  ⟨l.dedup, l.nodup_dedup, by simpa⟩

section
variable (ι κ : Type) [Enumeration ι] [Enumeration κ]

theorem toFinset_list [Fintype ι] [DecidableEq ι] : (list : List ι).toFinset = Finset.univ := by ext; simp

theorem card_eq [Fintype ι] : card ι = Fintype.card ι := by simpa using Fintype.card_congr (equiv ι)

@[simp] theorem card_fin (n : ℕ) : card (Fin n) = n := List.length_finRange

theorem card_prod : card (ι × κ) = card ι * card κ := List.length_product ..

end

variable {ι κ : Type} [Enumeration ι] [Enumeration κ] {M : Type*} [AddCommMonoid M]

theorem finset_card_le (s : Finset ι) : s.card ≤ card ι :=
  have := Fintype.ofEquiv _ (equiv ι)
  s.card_le_univ.trans_eq (card_eq ι).symm

theorem sum_map_list [Fintype ι] (f : ι → M) : ((list : List ι).map f).sum = ∑ j, f j := by
  classical rw [← List.sum_toFinset _ nodup, toFinset_list]

theorem sum_map_list_comp_le [PartialOrder M] [IsOrderedAddMonoid M] [CanonicallyOrderedAdd M] {e : κ → ι}
    (he : e.Injective) (g : ι → M) : ((list : List κ).map fun j => g (e j)).sum ≤ ((list : List ι).map g).sum := by
  classical
  have := Fintype.ofEquiv _ (equiv ι)
  have := Fintype.ofEquiv _ (equiv κ)
  rw [sum_map_list, sum_map_list]
  exact Finset.sum_le_sum_of_injOn e he.injOn (Finset.subset_univ _) (fun _ _ => le_rfl) fun _ _ _ => zero_le

/-- A list of pairs with each index once, in order, is the graph of a function. -/
theorem exists_graph {δ : ι → Type} {l : List (Σ j, δ j)} (h : l.map (·.1) = list) :
    ∃ f : ∀ j, δ j, (list : List ι).map (fun j => ⟨j, f j⟩) = l := by
  have value (j : ι) : ∃ s, ⟨j, s⟩ ∈ l := by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (h ▸ complete j)
    exact ⟨a.2, ha⟩
  choose f hf using value
  have unique a (ha : a ∈ l) : ⟨a.1, f a.1⟩ = a := List.inj_on_of_nodup_map (h ▸ nodup) (hf _) ha rfl
  refine ⟨f, ?_⟩
  rw [← h, List.map_map]
  exact (List.map_congr_left unique).trans l.map_id

end QL.Enumeration
