/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Distance.Rules
import QL.Prob.Pmf.FoldlM

/-! # Coordinates that are drawn one after the other -/

public section

namespace QL

variable {α : Type} [Zero α] {e : ℝ} {k : ℕ} {K K' : Fin k → (Fin k → α) → PMF α}

/-- The coordinates in `l` are drawn in turn, the coordinate `i` from `K i z`. -/
@[expose] noncomputable def inTurn (K : Fin k → (Fin k → α) → PMF α) (l : List (Fin k)) : PMF (Fin k → α) :=
  l.foldlM (fun z i => (K i z).map (Function.update z i)) 0

theorem tv_inTurn (h : ∀ i z, (K i z).totalVariation (K' i z) ≤ e) (l : List (Fin k)) :
    (inTurn K l).totalVariation (inTurn K' l) ≤ l.length * e :=
  PMF.tv_foldlM_le (fun i _ z => (PMF.tv_map_le ..).trans (h i z)) _

open Classical in
/-- Only the state with `0` at the place `i` leads to `z` in the last step. -/
private theorem real_inTurn (h : ∀ i j z x, j ≤ i → K i (Function.update z j x) = K i z) {l : List (Fin k)}
    (hl : l.Pairwise (· > ·)) (z : Fin k → α) :
    (inTurn K l).real z = if ∀ j ∉ l, z j = 0 then (l.map fun i => (K i z).real (z i)).prod else 0 := by
  induction l using List.reverseRecOn generalizing z with
  | nil => rw [inTurn, PMF.foldlM_nil]; by_cases e : z = 0 <;> simp [PMF.real, e]; exact Function.ne_iff.1 e
  | append_singleton l i ih =>
    obtain ⟨h₁, -, h₂⟩ := List.pairwise_append.1 hl
    have later j (hj : j ∈ l) : i < j := h₂ j hj i (by simp)
    have fresh : i ∉ l := fun hi => (later i hi).false
    have last : inTurn K (l ++ [i]) = (inTurn K l).bind fun z => (K i z).map (Function.update z i) :=
      PMF.foldlM_concat ..
    rw [last, PMF.real_bind, PMF.expectation, tsum_eq_single (Function.update z i 0) fun w hw => ?_]
    · have fiber : Function.update (Function.update z i 0) i ⁻¹' {z} = {z i} := by
        ext x
        simp [eq_comm]
      rw [← PMF.pr_singleton (PMF.map ..), PMF.pr_map, fiber, PMF.pr_singleton, h i i z 0 le_rfl, ih h₁,
        List.map_append, List.prod_append, List.map_congr_left (g := fun j => (K j z).real (z j)) fun j hj => by
          rw [h j i z 0 (later j hj).le, Function.update_of_ne (later j hj).ne']]
      have others : (∀ j ∉ l, Function.update z i 0 j = 0) ↔ ∀ j ∉ l ++ [i], z j = 0 := forall_congr' fun j => by
        by_cases j = i <;> simp [*]
      simp only [others]
      split <;> simp
    · by_cases hw' : w i = 0
      · rw [← PMF.pr_singleton (PMF.map ..), PMF.pr_map, show Function.update w i ⁻¹' {z} = ∅ from ?_, PMF.pr_empty,
          mul_zero]
        refine Set.eq_empty_of_forall_notMem fun x (hx : _ = z) => hw ?_
        rw [← hx, Function.update_idem, ← hw', Function.update_eq_self]
      · rw [ih h₁, ite_eq_right fun c => hw' (c i fresh), zero_mul]

theorem real_inTurn_all (h : ∀ i j z x, j ≤ i → K i (Function.update z j x) = K i z) (z : Fin k → α) :
    (inTurn K (List.finRange k).reverse).real z = ∏ i, (K i z).real (z i) := by
  rw [real_inTurn h (List.pairwise_reverse.2 (List.pairwise_lt_finRange k)), ite_eq_left (by simp), List.map_reverse,
    List.prod_reverse, Fin.prod_univ_def]

end QL
