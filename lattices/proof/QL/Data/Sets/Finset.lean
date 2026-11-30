/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Comb.List.Basic
public import QL.Data.Index.Choices
public import QL.Data.Number.Gcd
public import QL.Data.Sets.Multiset
public import QL.Comb.List.Sorted

/-! # Polynomial time: what is read off a finite set -/

public section

namespace QL

open Finset

variable {Γ : Ctx} {J K α : Γ.ι → Type} [∀ i, Enc (J i)] [∀ i, Enc (K i)] [∀ i, Enc (α i)]
  {n : Γ.ι → ℕ} {s t : ∀ i, Finset (J i)} {j : ∀ i, J i}

section
variable {u : ∀ i, Finset (K i)} {P : ∀ i, K i → Prop}

theorem PBd.card (hu : Poly Γ u) : PBd Γ fun i => #(u i) := hu.leafCount.of_le fun _ => (card_lt_leafCount_finset _).le
theorem Small.mem_finset (hu : Poly Γ u) : Small Γ K fun i x => x ∈ u i :=
  .of_le hu.leafCount fun _ _ => leafCount_le_of_mem_finset
theorem Small.subset (hu : Poly Γ u) : Small Γ (fun i => Finset (K i)) fun i v => v ⊆ u i :=
  .of_le hu.leafCount fun _ _ => leafCount_le_of_subset
theorem Small.finset (h : Small Γ K P) (hn : PBd Γ n) :
    Small Γ (fun i => Finset (K i)) fun i v => #v ≤ n i ∧ ∀ x ∈ v, P i x :=
  (h.multiset hn).of_leafCount_le fun _ v hv => ⟨v.1, hv, le_rfl⟩
theorem Small.finset_enum [∀ i, Enumeration (K i)] (hK : PolyEnum Γ K) :
    Small Γ (fun i => Finset (K i)) fun _ _ => True :=
  .of_le hK.leafCount fun _ s _ => leafCount_finset_le_enum s

end

namespace Poly

section
variable {P : ∀ i, J i → Prop}

@[poly] theorem finset_elems (hs : Poly Γ s) : Poly Γ fun i => elems (s i) := hs.of_enc fun _ => (enc_elems _).symm
/-- A function on a set, as a function on the list of its elements. -/
theorem onElems {f : ∀ i, J i → α i} (hf : Poly (Γ.ext J fun i j => j ∈ s i) fun p => f p.1 p.2.1) :
    Poly (Γ.ext J fun i j => j ∈ elems (s i)) fun p => f p.1 p.2.1 := hf.extMono fun _ _ => mem_elems.1
theorem finset_values {f : ∀ i, J i → α i} (hs : Poly Γ s)
    (hf : Poly (Γ.ext J fun i j => j ∈ s i) fun p => f p.1 p.2.1) :
    Poly Γ fun i => (elems (s i)).map (f i) := hs.finset_elems.list_map hf.onElems
@[poly] theorem finset_filter [∀ i, DecidablePred (P i)] (hs : Poly Γ s)
    (hP : Poly (Γ.ext J fun i j => j ∈ s i) fun p => P p.1 p.2.1) : Poly Γ fun i => (s i).filter (P i) :=
  (hs.finset_elems.list_filter (q := fun i j => P i j) (onElems (f := P) hP).decide).of_enc fun _ => enc_elems_filter ..
@[poly] theorem finset_card (hs : Poly Γ s) : PolyU Γ fun i => (s i).card :=
  hs.finset_elems.un_length.congr fun _ => by simp
@[poly] theorem finset_card_nat (hs : Poly Γ s) : Poly Γ fun i => (s i).card := PolyU.toPoly hs.finset_card
@[poly] theorem finset_nonempty (hs : Poly Γ s) : Poly Γ fun i => (s i).Nonempty :=
  hs.finset_elems.list_eq_nil.not.congr fun _ => by simp [← List.length_eq_zero_iff, nonempty_iff_ne_empty]
@[poly] theorem finset_forall (hs : Poly Γ s) (hP : Poly (Γ.ext J fun i j => j ∈ s i) fun p => P p.1 p.2.1) :
    Poly Γ fun i => ∀ j ∈ s i, P i j :=
  (hs.finset_elems.list_forall (P := P) (onElems (f := P) hP)).congr fun _ => by simp
@[poly high] theorem finset_exists (hs : Poly Γ s) (hP : Poly (Γ.ext J fun i j => j ∈ s i) fun p => P p.1 p.2.1) :
    Poly Γ fun i => ∃ j ∈ s i, P i j :=
  (hs.finset_elems.list_exists (P := P) (onElems (f := P) hP)).congr fun _ => by simp
@[poly] theorem finset_sort {r : ∀ i, J i → J i → Prop} [∀ i, DecidableRel (r i)] [∀ i, IsTrans (J i) (r i)]
    [∀ i, Std.Antisymm (r i)] [∀ i, Std.Total (r i)] (hs : Poly Γ s)
    (hr : Poly (Γ.all fun i => J i × J i) fun p => r p.1 p.2.1.1 p.2.1.2) : Poly Γ fun i => (s i).sort (r i) :=
  (hs.finset_elems.list_insertionSort (atExt₂ r hr var.fst var.snd)).congr fun i =>
    (Finset.sort_eq_of_pairwise ((Multiset.coe_eq_coe.2 (List.perm_insertionSort ..)).trans (coe_elems _))
      (List.pairwise_insertionSort (r i) _)).symm
@[poly] theorem orderEmbOfFin [∀ i, LinearOrder (J i)] {h : ∀ i, (s i).card = n i} {k : ∀ i, Fin (n i)} (hs : Poly Γ s)
    (hk : Poly Γ k) (hr : PolyLE Γ J) :
    Poly Γ fun i => (s i).orderEmbOfFin (h i) (k i) :=
  option_get (h := fun i => by simp [h]) ((hs.finset_sort (r := fun _ => (· ≤ ·)) hr).list_getElem?_un
    (.of_le hk hs.finset_card fun i => (k i).2.le.trans (h i).ge)) |>.congr fun i => by simp [orderEmbOfFin_apply]

/-- A fold with a commutative and associative operation; the partial results must be small. -/
@[poly low] theorem finset_fold {op : ∀ i, α i → α i → α i} [∀ i, Std.Commutative (op i)] [∀ i, Std.Associative (op i)]
    {a : ∀ i, α i} {f : ∀ i, J i → α i} (hs : Poly Γ s) (ha : Poly Γ a)
    (hf : Poly (Γ.ext J fun i j => j ∈ s i) fun p => f p.1 p.2.1)
    (hop : Poly (Γ.all fun i => α i × α i) fun p => op p.1 p.2.1.1 p.2.1.2)
    (small : Small Γ α fun i x => ∃ u ⊆ s i, x = u.fold (op i) (a i) (f i)) :
    Poly Γ fun i => (s i).fold (op i) (a i) (f i) := by
  have e i (l : List (J i)) (h : l.Nodup) :
      fold (op i) (a i) (f i) ⟨l, h⟩ = l.foldr (fun j x => op i (f i j) x) (a i) := by
    simp [fold, Multiset.coe_fold_r, List.foldr_map]
  refine (foldr (f := fun i j x => op i (f i j) x) hs.finset_elems ha
    (atExt₂ op hop (atExt (f := f) hf var.fst ?_) var.snd)
    (small.mono ?_)).congr fun i => (e i _ nodup_elems).symm.trans (by congr; exact coe_elems _)
  · rintro ⟨i, x, u, v, h, -⟩
    simp [← mem_elems, h]
  · rintro i x ⟨u, v, h, rfl⟩
    exact ⟨⟨v, (h ▸ nodup_elems).of_append_right⟩, fun j hj => mem_elems.1 (h ▸ List.mem_append_right _ hj),
      (e ..).symm⟩

/-- A fold with an operation that returns one of its arguments. -/
theorem finset_fold_choice {op : ∀ i, α i → α i → α i} [∀ i, Std.Commutative (op i)] [∀ i, Std.Associative (op i)]
    {a : ∀ i, α i} {f : ∀ i, J i → α i} (hs : Poly Γ s) (ha : Poly Γ a)
    (hf : Poly (Γ.ext J fun i j => j ∈ s i) fun p => f p.1 p.2.1)
    (hop : Poly (Γ.all fun i => α i × α i) fun p => op p.1 p.2.1.1 p.2.1.2) (h : ∀ i x y, op i x y = x ∨ op i x y = y) :
    Poly Γ fun i => (s i).fold (op i) (a i) (f i) := by
  refine finset_fold hs ha hf hop ((ha.small.or ((Small.mem hs.finset_elems).image hf.onElems)).mono ?_)
  rintro i _ ⟨u, hu, rfl⟩
  induction u using cons_induction with
  | empty => simp
  | cons j u hj ih =>
    rw [fold_cons]
    rcases h i (f i j) (fold (op i) (a i) (f i) u) with e | e <;> rw [e]
    · exact .inr ⟨j, mem_elems.2 (hu (mem_cons_self ..)), rfl⟩
    · exact ih ((subset_cons _).trans hu)

section
variable [∀ i, LinearOrder (α i)] {f : ∀ i, J i → α i} (hs : Poly Γ s)
  (hf : Poly (Γ.ext J fun i j => j ∈ s i) fun p => f p.1 p.2.1)
  (hle : PolyLE Γ α)
include hs hf hle

@[poly] theorem finset_fold_max {a : ∀ i, α i} (ha : Poly Γ a) : Poly Γ fun i => (s i).fold max (a i) (f i) :=
  finset_fold_choice hs ha hf (hle.max_of_le_test var.fst var.snd) fun _ => max_choice
@[poly] theorem finset_fold_min {a : ∀ i, α i} (ha : Poly Γ a) : Poly Γ fun i => (s i).fold min (a i) (f i) :=
  finset_fold_choice hs ha hf (hle.min_of_le_test var.fst var.snd) fun _ => min_choice
end

@[poly] theorem finset_sup_nat {f : ∀ i, J i → ℕ} (hs : Poly Γ s)
    (hf : Poly (Γ.ext J fun i j => j ∈ s i) fun p => f p.1 p.2.1) :
    Poly Γ fun i => (s i).sup (f i) := finset_fold_max hs hf (var.fst.nat_le var.snd) (const 0)

@[poly] theorem first? (hs : Poly Γ s) : Poly Γ fun i => first? (s i) := hs.finset_elems.list_head?
theorem finset_eq_empty (hs : Poly Γ s) : Poly Γ fun i => s i = ∅ :=
  hs.finset_nonempty.not.congr fun _ => propext not_nonempty_iff_eq_empty

variable [∀ i, Enc.Injective (J i)]

@[poly] theorem finset_mem (hj : Poly Γ j) (hs : Poly Γ s) : Poly Γ fun i => j i ∈ s i :=
  (hj.list_mem hs.finset_elems).congr fun _ => by simp
@[poly] theorem finset_subset (hs : Poly Γ s) (ht : Poly Γ t) : Poly Γ fun i => s i ⊆ t i :=
  finset_forall (P := fun i j => j ∈ t i) hs (var.finset_mem ht.weaken)
@[poly] theorem finset_disjoint (hs : Poly Γ s) (ht : Poly Γ t) : Poly Γ fun i => Disjoint (s i) (t i) :=
  (finset_forall (P := fun i j => j ∉ t i) hs (var.finset_mem ht.weaken).not).congr fun _ => propext disjoint_left.symm

variable [∀ i, DecidableEq (J i)]

@[poly] theorem finset_inter (hs : Poly Γ s) (ht : Poly Γ t) : Poly Γ fun i => s i ∩ t i :=
  (finset_filter (P := fun i j => j ∈ t i) hs (var.finset_mem ht.weaken)).congr fun _ => filter_mem_eq_inter
@[poly] theorem finset_sdiff (hs : Poly Γ s) (ht : Poly Γ t) : Poly Γ fun i => s i \ t i :=
  (finset_filter (P := fun i j => j ∉ t i) hs (var.finset_mem ht.weaken).not).congr fun _ => (sdiff_eq_filter ..).symm
@[poly] theorem finset_erase (hs : Poly Γ s) (hj : Poly Γ j) : Poly Γ fun i => (s i).erase (j i) := by
  exact (finset_filter (P := fun i k => k ≠ j i) hs (var.ne hj.weaken)).congr fun _ => filter_ne' ..

end

/-! ## Sums and products of natural numbers -/

section
variable {f : ∀ i, J i → ℕ} (hs : Poly Γ s)
include hs

@[poly] theorem finset_sum_nat (hf : Poly (Γ.ext J fun i j => j ∈ s i) fun p => f p.1 p.2.1) :
    Poly Γ fun i => ∑ j ∈ s i, f i j := by
  obtain ⟨m, hm, le⟩ := (onElems (f := f) hf).leafCount.of_ext (.mem hs.finset_elems)
  refine (list_sum_small (hs.finset_values hf) hs.finset_card.bd (by simp) (const 0) (var.fst.nat_add var.snd)
    (.nat_le_two_pow hm) (fun i => List.forall_mem_map.2 fun j hj => le_of_leafCount (le i j hj))
    ((Small.nat_le_two_pow (hs.finset_card.bd.add hm)).mono ?_)).congr fun _ => sum_elems ..
  rintro i _ ⟨u, few, terms, rfl⟩
  calc u.sum ≤ u.length * 2 ^ m i := List.sum_le_length_nsmul u _ terms
    _ ≤ 2 ^ (s i).card * 2 ^ m i := Nat.mul_le_mul_right _ (few.trans Nat.lt_two_pow_self.le)
    _ = 2 ^ ((s i).card + m i) := (pow_add ..).symm

@[poly] theorem finset_prod_nat (hf : Poly (Γ.ext J fun i j => j ∈ s i) fun p => f p.1 p.2.1) :
    Poly Γ fun i => ∏ j ∈ s i, f i j := (hs.finset_values hf).nat_list_prod.congr fun _ => prod_elems ..

@[poly] theorem finset_sum_un (hf : PolyU (Γ.ext J fun i j => j ∈ s i) fun p => f p.1 p.2.1) :
    PolyU Γ fun i => ∑ j ∈ s i, f i j :=
  (un_sum (f := f) hs.finset_elems (onElems (f := fun i j => UnaryNumber.mk (f i j)) hf)).congr fun _ =>
    congrArg _ (sum_elems ..)

end

end Poly

end QL
