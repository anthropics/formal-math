/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Tensor
public import QL.Tactic.Small

/-! # The sets of `c` indices below `δ` -/

public section

namespace QL

open Set.powersetCard

variable {δ c : ℕ}

theorem wedge_apply {R : Type*} [CommRing R] (x : Fin c → Fin δ → R) (S : IndexSubset δ c) :
    wedge x S = ((Matrix.of x).submatrix id S.increasingList).det := rfl

theorem mem_head {h : c ≤ δ} {x : Fin δ} : x ∈ (head h).1 ↔ x.1 < c := by
  rw [mem_coe_iff, head, mem_ofFinEmbEquiv_iff_mem_range]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ i.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩

theorem head_cast {c' : ℕ} (h : c = c') (hc : c ≤ δ) : (head hc).cast h = head (h ▸ hc) := by
  subst h
  rfl

theorem IndexSubset.coe_eq_univ (S : IndexSubset δ δ) : S.1 = Finset.univ :=
  Finset.eq_univ_of_card _ ((card_eq S).trans (Fintype.card_fin δ).symm)

/-- `∧^δ` has rank one. -/
instance : Unique (IndexSubset δ δ) :=
  ⟨⟨head le_rfl⟩, fun S => Subtype.ext (S.coe_eq_univ.trans (IndexSubset.coe_eq_univ _).symm)⟩

theorem IndexSubset.exists_increasingList_eq (S : IndexSubset δ c) {a : Fin δ} (h : a ∈ S.1) :
    ∃ r, S.increasingList r = a :=
  (mem_range_ofFinEmbEquiv_symm_iff_mem S _).2 h

variable {M : Type*} [CommMonoid M]

theorem IndexSubset.prod_eq_prod_increasingList (S : IndexSubset δ c) (f : Fin δ → M) :
    ∏ a ∈ S.1, f a = ∏ r, f (S.increasingList r) :=
  (Finset.prod_coe_sort S.1 f).symm.trans (Fintype.prod_equiv (orderIsoOfFin S).toEquiv _ _ fun _ => rfl).symm

/-- Each index lies in `(δ - 1) choose (c - 1)` of the sets of `c` indices. -/
theorem IndexSubset.prod_prod (t : Fin δ → M) (hc : 1 ≤ c) :
    ∏ S : IndexSubset δ c, ∏ i ∈ S.1, t i = (∏ i, t i) ^ (δ - 1).choose (c - 1) := by
  rw [← Finset.prod_subtype (Finset.univ.powersetCard c) (p := (· ∈ Set.powersetCard (Fin δ) c))
    (by simp [Set.powersetCard.mem_iff]) fun S => ∏ i ∈ S, t i, ← Finset.prod_pow,
    Finset.prod_comm' (t' := Finset.univ) (s' := fun i => (Finset.univ.powersetCard c).filter ({i} ⊆ ·)) (by simp)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finset.prod_const, Finset.card_filter_powersetCard_subset _ _ _ (Finset.subset_univ _) (by simpa)]
  simp

end QL
