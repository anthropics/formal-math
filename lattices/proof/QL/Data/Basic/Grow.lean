/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Basic.List
public import QL.Comb.List.Grow

/-! # Polynomial time: lists that grow by members that are new -/

public section

namespace QL

variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {old : ∀ i, List (α i) → α i → Prop}
  [∀ i L x, Decidable (old i L x)] {cands : ∀ i, List (α i) → List (α i)} {l : ∀ i, List (α i)} {n : Γ.ι → ℕ}

theorem Poly.keepNew (hl : Poly Γ l)
    (h : Poly (Γ.ext (fun i => List (α i) × α i) fun i p => p.1 ⊆ l i ∧ p.2 ∈ l i) fun p => old p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i => keepNew (old i) (l i) := by
  have kept {i u v} (split : l i = u ++ v) : (QL.keepNew (old i) u).Sublist (l i) :=
    split ▸ keepNew_sublist.trans (List.sublist_append_left ..)
  refine .foldl hl .nil (.ite' (h.extMono₂ (f := old) ?_) (by poly) (by poly)) ((Small.sublist hl).mono ?_)
  · exact fun i p ⟨u, v, split, state⟩ => ⟨state ▸ (kept split).subset, by simp [split]⟩
  · exact fun i L ⟨u, v, split, state⟩ => state ▸ kept split

/-- The members and the candidates have the property `P`, which bounds their size. -/
theorem Poly.saturate {P : ∀ i, α i → Prop} (small : Small Γ α P) (hn : PolyU Γ n) (hl : Poly Γ l)
    (start : ∀ i, ∀ x ∈ l i, P i x) (step : ∀ i L, (∀ x ∈ L, P i x) → ∀ c ∈ cands i L, P i c)
    (hc : Poly (Γ.ext (fun i => List (α i)) fun i L => ∀ x ∈ L, P i x) fun p => cands p.1 p.2.1)
    (h : Poly ((Γ.ext (fun i => List (α i)) fun i L => ∀ x ∈ L, P i x).ext (fun p => α p.1) fun p => P p.1)
      fun p => old p.1.1 p.1.2.1 p.2.1) : Poly Γ fun i => saturate (old i) (cands i) (n i) (l i) := by
  have once : Poly (Γ.ext (fun i => List (α i)) fun i L => ∀ x ∈ L, P i x) fun p =>
      adjoinNew (old p.1) (cands p.1) p.2.1 := by
    refine Poly.var.list_append (hc.list_find? (.decide (.not ?_))).option_toList
    refine h.le (Ctx.Le.refl.ext.cut (small.weaken.var fun p => ?_) fun p => ?_)
    exacts [step _ _ p.2.2, step _ _ p.1.2.2 _ p.2.2]
  refine .iterate hn hl (once.extMono ?_)
    ((small.list ((PBd.length hl).add hn.bd)).mono ?_)
  · rintro i _ ⟨j, -, rfl⟩
    exact forall_mem_saturate (start i) (step i)
  · rintro i _ ⟨j, hj, rfl⟩
    exact ⟨length_saturate_le.trans (Nat.add_le_add_left hj _), forall_mem_saturate (start i) (step i)⟩

end QL
