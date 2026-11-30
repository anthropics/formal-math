/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Comb.Components
public import QL.Data.Sets.Build
public import QL.Comb.Closure

/-! # Polynomial time: closures and connected components -/

public section

namespace QL

open Finset Relation

variable {Γ : Ctx} {J : Γ.ι → Type} [∀ i, Enc (J i)] [∀ i, Enc.Injective (J i)] {s t u : ∀ i, Finset (J i)}

/-- The set `u` of all that is reached from `t`, where `f x` is what is reached from `x` in one step: it is computed if
it is small. -/
theorem Poly.reached {f : ∀ i, J i → Finset (J i)} (ht : Poly Γ t)
    (hf : Poly (Γ.ext J fun i x => x ∈ u i) fun p => f p.1 p.2.1) (small : PBd Γ fun i => QL.leafCount (u i))
    (h : ∀ i b, b ∈ u i ↔ ∃ a ∈ t i, ReflTransGen (fun x y => y ∈ f i x) a b) : Poly Γ u := by
  classical
  have inside i x : (∃ j ≤ #(u i), x = (widen (f i))^[j] (t i)) → x ⊆ u i :=
    fun ⟨j, _, e⟩ => e ▸ iterate_widen_subset (h i) j
  have round : Poly (Γ.ext _ fun i x => ∃ j ≤ #(u i), x = (widen (f i))^[j] (t i)) fun p => widen (f p.1) p.2.1 :=
    var.finset_union (var.finset_biUnion (feed (f := f) hf Ctx.Le.refl.ext⁺ var fun p => inside _ _ p.1.2.2 p.2.2))
  refine iterate_rest (fun i x => widen (f i) x ⊆ x) (small.of_le fun _ => (card_lt_leafCount_finset _).le) ht
    (fun i => iterate_widen_card (h i)) (fun i => ?_) (fun _ _ closed => closed.antisymm subset_union_left)
    (round.finset_subset var) (round.extMono fun _ _ => And.left)
    (.of_le small fun i x hx => leafCount_le_of_subset (inside i x hx))
  simpa only [Function.iterate_succ_apply', iterate_widen_card (h i)] using iterate_widen_subset (h i) (#(u i) + 1)

variable {r : ∀ i, J i → J i → Prop}

@[poly] theorem Poly.closureIn (hs : Poly Γ s) (ht : Poly Γ t)
    (hr : Poly (Γ.ext (fun i => J i × J i) fun i p => p.1 ∈ s i ∧ p.2 ∈ s i) fun p => r p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i => closureIn (s i) (r i) (t i) := by
  classical
  refine reached (f := fun i x => {y ∈ s i | x ∈ s i ∧ r i x y}) (ht.finset_inter hs)
    (finset_filter hs.weaken ((var.weaken.finset_mem hs.weaken⁺).and
      (feed₂ (f := r) hr Ctx.Le.refl.ext⁺ var.weaken.weakenSub var.weakenSub fun p => by exact ⟨p.2, p.1.2.2⟩)))
    (hs.leafCount.of_le fun _ => leafCount_le_of_subset closureIn_subset) fun i b => ?_
  have e : (fun x y => y ∈ ({y ∈ s i | x ∈ s i ∧ r i x y} : Finset _)) = RelIn (s i) (r i) := by
    ext; simp [RelIn, and_left_comm]
  rw [e, mem_closureIn]
  refine ⟨fun ⟨hb, a, ha, l⟩ => ⟨a, mem_inter.2 ⟨ha, ?_⟩, l⟩,
    fun ⟨a, ha, l⟩ => ⟨Linked.mem l (mem_inter.1 ha).2, a, (mem_inter.1 ha).1, l⟩⟩
  rcases l.cases_head with rfl | ⟨_, o, -⟩
  exacts [hb, o.1]

@[poly] theorem Poly.compOf {a : ∀ i, J i} (hs : Poly Γ s) (ha : Poly Γ a)
    (hr : Poly (Γ.ext (fun i => J i × J i) fun i p => p.1 ∈ s i ∧ p.2 ∈ s i) fun p => r p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i => compOf (s i) (r i) (a i) := hs.closureIn ha.finset_singleton hr

@[poly] theorem Poly.comps (hs : Poly Γ s)
    (hr : Poly (Γ.ext (fun i => J i × J i) fun i p => p.1 ∈ s i ∧ p.2 ∈ s i) fun p => r p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i => comps (s i) (r i) := by
  classical
  refine (finset_image (f := fun i => QL.compOf (s i) (r i)) hs (compOf hs.weaken var
    (feed₂ (f := r) hr Ctx.Le.refl.ext⁺ var.fst var.snd fun p => by exact p.2.2))).congr fun _ => ?_
  ext; rw [mem_comps, mem_image]

end QL
