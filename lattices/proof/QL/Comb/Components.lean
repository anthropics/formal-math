/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Components
public import QL.Tactic.Small
public import Mathlib.Order.Partition.Finpartition
import QL.Comb.Closure

/-! # Closures and connected components of finite sets -/

public section

namespace QL

open Finset Relation

variable {α β : Type} {s t : Finset α} {r : α → α → Prop} {a b : α}

theorem Linked.mem (h : Linked s r a b) (ha : a ∈ s) : b ∈ s := h.preserves (fun _ _ e _ => e.2.1) ha

theorem Linked.symm (hr : ∀ a ∈ s, ∀ b ∈ s, r a b → r b a) (h : Linked s r a b) : Linked s r b a :=
  ReflTransGen.mono (fun _ _ e => ⟨e.2.1, e.1, hr _ e.1 _ e.2.1 e.2.2⟩) _ _ (ReflTransGen.swap _ _ h)

theorem mem_closureIn : b ∈ closureIn s r t ↔ b ∈ s ∧ ∃ a ∈ t, Linked s r a b := by simp [closureIn]

theorem closureIn_subset : closureIn s r t ⊆ s := fun _ h => (mem_closureIn.1 h).1

/-- The closure is the least closed set. -/
theorem closureIn_induction {P : α → Prop} (h₀ : ∀ a ∈ t, P a) (h : ∀ a ∈ s, ∀ b ∈ s, r a b → P a → P b)
    (hb : b ∈ closureIn s r t) : P b :=
  have ⟨_, a, ha, path⟩ := mem_closureIn.1 hb; path.preserves (fun _ _ e => h _ e.1 _ e.2.1 e.2.2) (h₀ a ha)

theorem mem_compOf : b ∈ compOf s r a ↔ b ∈ s ∧ Linked s r a b := by simp [compOf, mem_closureIn]

theorem compOf_subset : compOf s r a ⊆ s := closureIn_subset

theorem mem_compOf_self (ha : a ∈ s) : a ∈ compOf s r a := mem_compOf.2 ⟨ha, .refl⟩

theorem mem_comps {c : Finset α} : c ∈ comps s r ↔ ∃ a ∈ s, compOf s r a = c := by simp [comps]

theorem compOf_mem_comps (ha : a ∈ s) : compOf s r a ∈ comps s r := mem_comps.2 ⟨a, ha, rfl⟩

theorem subset_of_mem_comps {c : Finset α} (h : c ∈ comps s r) : c ⊆ s :=
  have ⟨_, _, e⟩ := mem_comps.1 h; e ▸ compOf_subset

theorem nonempty_of_mem_comps {c : Finset α} (h : c ∈ comps s r) : c.Nonempty :=
  have ⟨a, ha, e⟩ := mem_comps.1 h; ⟨a, e ▸ mem_compOf_self ha⟩

theorem exists_mem_comps (ha : a ∈ s) : ∃ c ∈ comps s r, a ∈ c := ⟨_, compOf_mem_comps ha, mem_compOf_self ha⟩

theorem biUnion_comps [DecidableEq α] : (comps s r).biUnion id = s :=
  subset_antisymm (biUnion_subset.2 fun _ => subset_of_mem_comps) fun _ ha => mem_biUnion.2 (exists_mem_comps ha)

theorem card_comps_le : #(comps s r) ≤ #s := by unfold comps; convert card_image_le

section
variable (hr : ∀ a ∈ s, ∀ b ∈ s, r a b → r b a) {c d : Finset α}
include hr

theorem compOf_eq (h : Linked s r a b) : compOf s r a = compOf s r b := by
  ext x
  simp only [mem_compOf]
  exact and_congr_right fun _ => ⟨(h.symm hr).trans, h.trans⟩

theorem eq_compOf_of_mem (hc : c ∈ comps s r) (ha : a ∈ c) : c = compOf s r a := by
  obtain ⟨_, -, rfl⟩ := mem_comps.1 hc
  exact compOf_eq hr (mem_compOf.1 ha).2

/-- The components of a symmetric relation are a partition. -/
@[expose, simps! parts] noncomputable def compsPartition [DecidableEq α] : Finpartition s :=
  .ofExistsUnique (comps s r) (fun _ => subset_of_mem_comps)
    (fun _ ha => ⟨_, ⟨compOf_mem_comps ha, mem_compOf_self ha⟩, fun _ h => eq_compOf_of_mem hr h.1 h.2⟩)
    fun h => not_nonempty_empty (nonempty_of_mem_comps h)

theorem disjoint_comps (hc : c ∈ comps s r) (hd : d ∈ comps s r) (h : c ≠ d) : Disjoint c d := by
  classical exact (compsPartition hr).disjoint hc hd h

theorem sum_card_comps : ∑ c ∈ comps s r, #c = #s := by classical exact (compsPartition hr).sum_card_parts

end

/-! ### Transport -/

section
variable [DecidableEq β] {e : α → β} {r' : β → β → Prop}
  (h : ∀ a ∈ s, ∀ b ∈ s, r' (e a) (e b) ↔ r a b)
include h

theorem linked_image {y : β} (ha : a ∈ s) : Linked (s.image e) r' (e a) y ↔ ∃ b ∈ s, Linked s r a b ∧ e b = y := by
  constructor
  · refine fun l => l.preserves (P := fun y => ∃ b ∈ s, Linked s r a b ∧ e b = y) ?_ ⟨a, ha, .refl, rfl⟩
    rintro _ _ o ⟨b, hb, l, rfl⟩
    obtain ⟨c, hc, rfl⟩ := mem_image.1 o.2.1
    exact ⟨c, hc, l.tail ⟨hb, hc, (h _ hb _ hc).1 o.2.2⟩, rfl⟩
  · rintro ⟨b, -, l, rfl⟩
    exact l.lift e fun x y o => ⟨mem_image_of_mem _ o.1, mem_image_of_mem _ o.2.1, (h _ o.1 _ o.2.1).2 o.2.2⟩

theorem closureIn_image (ht : t ⊆ s) : closureIn (s.image e) r' (t.image e) = (closureIn s r t).image e := by
  ext y
  simp only [mem_closureIn, mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨-, a, ha, l⟩
    obtain ⟨b, hb, l, e⟩ := (linked_image h (ht ha)).1 l
    exact ⟨b, ⟨hb, a, ha, l⟩, e⟩
  · rintro ⟨b, ⟨hb, a, ha, l⟩, e⟩
    exact ⟨⟨b, hb, e⟩, a, ha, (linked_image h (ht ha)).2 ⟨b, hb, l, e⟩⟩

theorem compOf_image (ha : a ∈ s) : compOf (s.image e) r' (e a) = (compOf s r a).image e := by
  rw [compOf, ← image_singleton, closureIn_image h (by simpa), compOf]

theorem comps_image : comps (s.image e) r' = (comps s r).image (image e) := by
  ext c
  simp only [mem_comps, mem_image, exists_exists_and_eq_and]
  exact exists_congr fun a => and_congr_right fun ha => by rw [compOf_image h ha]

end

end QL
