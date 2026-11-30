/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Comb.List.Family
public import QL.Comb.Tuples
public import QLStatement.Base.Math.ListSpan

/-! # Lists of vectors

The span of a list is `listSpan R l`, or `span R (f '' {x | x ∈ l})` for a list of data; `Comb/List/Family` computes
these sets. -/

public section

open Submodule

variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {l : List M}

namespace QL

variable (l) (l' : List M) (x : M)

@[simp] theorem listSpan_nil : listSpan R ([] : List M) = ⊥ := by simp [listSpan]

@[simp] theorem listSpan_cons : listSpan R (x :: l) = (R ∙ x) ⊔ listSpan R l := by
  rw [listSpan, List.setOfPred_mem_cons, span_insert]

@[simp] theorem listSpan_append : listSpan R (l ++ l') = listSpan R l ⊔ listSpan R l' := by
  rw [listSpan, List.setOfPred_mem_append, span_union]

theorem listSpan_ofFn {r : ℕ} (b : Fin r → M) : listSpan R (List.ofFn b) = span R (Set.range b) := by
  rw [listSpan, List.setOfPred_mem_ofFn]

theorem listSpan_eq_span_get : listSpan R l = span R (Set.range l.get) := by rw [← listSpan_ofFn, List.ofFn_get]

theorem fg_listSpan : (listSpan R l).FG := fg_span l.finite_toSet

end QL

/-- Zeros at the end do not change the span. -/
theorem QL.span_padRows {m : ℕ} (len : l.length ≤ m) : span R (Set.range (padRows m l)) = span R {x | x ∈ l} := by
  refine le_antisymm (span_le.2 (Set.range_subset_iff.2 fun i => ?_)) (span_mono fun u hu => ?_)
  · rcases lt_or_ge i.1 l.length with lt | le
    exacts [padRows_of_lt lt ▸ subset_span (l.get_mem _), padRows_of_le le ▸ zero_mem _]
  · obtain ⟨k, rfl⟩ := List.get_of_mem hu
    exact ⟨k.castLE len, padRows_of_lt k.2⟩
