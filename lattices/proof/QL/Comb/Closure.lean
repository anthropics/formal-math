/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import QL.Tactic.Small
import Mathlib.Order.Iterate
import QL.Comb.Iterate

/-! # What is reached by chains of steps; how it is found by rounds -/

public section

/-- What each step preserves, a chain of steps preserves. -/
theorem Relation.ReflTransGen.preserves {α : Type*} {r : α → α → Prop} {P : α → Prop} {a b : α}
    (path : ReflTransGen r a b) (step : ∀ x y, r x y → P x → P y) (start : P a) : P b := by
  induction path with
  | refl => exact start
  | tail _ e ih => exact step _ _ e ih

namespace QL

open Finset Relation

variable {α : Type*} [DecidableEq α] {f : α → Finset α} {t u : Finset α}

variable (f) in
/-- The set `x` with all that is reached from it in one step. -/
@[expose] def widen (x : Finset α) : Finset α := x ∪ x.biUnion f

variable (h : ∀ b, b ∈ u ↔ ∃ a ∈ t, ReflTransGen (fun x y => y ∈ f x) a b)
include h

theorem iterate_widen_subset (j : ℕ) : (widen f)^[j] t ⊆ u :=
  Function.Iterate.rec (· ⊆ u) (fun a ha => (h a).2 ⟨a, ha, .refl⟩) (fun _ sub => union_subset sub <|
    biUnion_subset.2 fun x hx y hy => have ⟨a, ha, path⟩ := (h x).1 (sub hx); (h y).2 ⟨a, ha, path.tail hy⟩) j

/-- Each round adds an element until all is reached. -/
theorem iterate_widen_card : (widen f)^[#u] t = u := by
  obtain many | closed := le_measure_iterate_or_fixed (f := widen f) (μ := card)
    (fun x ne => card_lt_card (subset_union_left.ssubset_of_ne ne.symm)) t #u
  · exact eq_of_subset_of_card_le (iterate_widen_subset h _) (by omega)
  refine (iterate_widen_subset h _).antisymm fun b hb => ?_
  obtain ⟨a, ha, path⟩ := (h b).1 hb
  exact path.preserves (fun _ _ step mem => closed.le (mem_union_right _ (mem_biUnion.2 ⟨_, mem, step⟩)))
    (Function.id_le_iterate_of_id_le (f := widen f) (fun _ => subset_union_left) _ t ha)

end QL
