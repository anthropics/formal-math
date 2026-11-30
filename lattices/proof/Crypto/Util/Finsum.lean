/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Finite sums and sets under a change of finitely many values -/

namespace Crypto

/-- Raising `f` on a finite set `A`, by at most `c a` at each `a ∈ A`, raises its sum by at most `∑ c`; sums with
infinite support are `0`. -/
public theorem finsum_changes_le {f g : ℕ → ℕ} (A : Finset ℕ) {c : ℕ → ℕ} (hg : ∀ i ∉ A, g i = f i)
    (hA : ∀ a ∈ A, g a ≤ f a + c a) : ∑ᶠ i, g i ≤ (∑ᶠ i, f i) + ∑ a ∈ A, c a := by
  by_cases hf : f.support.Finite
  · have sub : g.support ⊆ ↑(hf.toFinset ∪ A) := fun i hi => by by_cases h : i ∈ A <;> simp_all
    rw [finsum_eq_sum_of_support_subset g sub, finsum_eq_sum_of_support_subset f (s := hf.toFinset ∪ A) (by simp)]
    refine (Finset.sum_le_sum (g := fun i => f i + if i ∈ A then c i else 0) fun i _ => ?_).trans_eq
      (by simp [Finset.sum_add_distrib])
    split
    exacts [hA i ‹_›, (hg i ‹_›).le]
  · rw [finsum_of_infinite_support
      (((Set.not_finite.1 hf).sdiff A.finite_toSet).mono fun i hi e => hi.1 ((hg i hi.2).symm.trans e))]
    exact Nat.zero_le _

/-- Sets that agree outside `A` differ in size by at most its size; infinite sets have size `0`. -/
public theorem ncard_changes_le {p q : ℕ → Prop} (A : Finset ℕ) (h : ∀ a ∉ A, p a ↔ q a) :
    {a | p a}.ncard ≤ {a | q a}.ncard + A.card := by
  by_cases hfin : {a | q a}.Finite
  · refine (Set.ncard_le_ncard (fun a ha => ?_) (hfin.union A.finite_toSet)).trans
      ((Set.ncard_union_le _ _).trans_eq (by rw [Set.ncard_coe_finset]))
    exact (em (a ∈ A)).symm.imp_left fun hA => (h a hA).1 ha
  · have : {a | p a}.Infinite := Set.Infinite.mono (s := {a | q a} \ (A : Set ℕ))
      (fun a ⟨ha, hA⟩ => (h a hA).2 ha) ((Set.not_finite.1 hfin).sdiff A.finite_toSet)
    rw [this.ncard]; exact Nat.zero_le _

end Crypto
