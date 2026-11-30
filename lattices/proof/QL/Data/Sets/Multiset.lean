/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Binary
public import QL.Tree.Size.Sets

/-! # Polynomial time: multisets

A multiset is encoded by the list of its elements in the order of their encodings. -/

public section

namespace QL

variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {s : ∀ i, Multiset (α i)} {a : ∀ i, α i}
  {P : ∀ i, α i → Prop} {n : Γ.ι → ℕ}

theorem Small.multiset (h : Small Γ α P) (hn : PBd Γ n) :
    Small Γ (fun i => Multiset (α i)) fun i v => v.card ≤ n i ∧ ∀ x ∈ v, P i x :=
  have ⟨_, h, e⟩ := h
  ⟨_, (hn.mul h).add (.const 1), fun i _ hu => by grw [leafCount_multiset_le fun x hx => e i x (hu.2 x hx), hu.1]⟩

namespace Poly

@[poly] theorem val_le {a b : Γ.ι → BinaryTree} (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i ≤ b i :=
  ha.val_prefixCode.bits_le hb.val_prefixCode
@[poly] theorem val_lt {a b : Γ.ι → BinaryTree} (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => a i < b i :=
  (hb.val_le ha).lt_of_le_test
@[poly] theorem encLe {b : ∀ i, α i} (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => encLe (a i) (b i) :=
  ha.enc.val_le hb.enc

@[poly] theorem multiset_coe {l : ∀ i, List (α i)} (hl : Poly Γ l) : Poly Γ fun i => (l i : Multiset (α i)) :=
  (list_insertionSort (r := fun _ => QL.encLe) hl (encLe var.fst var.snd)).of_enc fun _ =>
    (enc_of_pairwise (List.pairwise_insertionSort ..)).trans
      (congrArg QL.enc (Multiset.coe_eq_coe.2 (List.perm_insertionSort ..)))

variable [∀ i, Enc.Injective (α i)]

@[poly] theorem multiset_sort (hs : Poly Γ s) :
    Poly Γ fun i => (s i).sort QL.encLe := hs.of_enc fun _ => (enc_sort _).symm
@[poly] theorem multiset_map {β : Γ.ι → Type} [∀ i, Enc (β i)] {f : ∀ i, α i → β i} (hs : Poly Γ s)
    (hf : Poly (Γ.ext α fun i x => x ∈ s i) fun p => f p.1 p.2.1) : Poly Γ fun i => (s i).map (f i) :=
  (hs.multiset_sort.list_map (hf.extMono fun _ _ h => (Multiset.mem_sort _).1 h)).multiset_coe.congr fun _ => by
    rw [← Multiset.map_coe, Multiset.sort_eq]

end Poly

end QL
