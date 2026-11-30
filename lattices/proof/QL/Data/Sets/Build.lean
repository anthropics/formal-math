/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Sets.Finset
public import Mathlib.Data.Set.PowersetCard

/-! # Polynomial time: finite sets are built -/

public section

namespace QL

open Finset
open scoped Pointwise Sets

variable {Γ : Ctx} {J K α : Γ.ι → Type} [∀ i, Enc (J i)] [∀ i, Enc (K i)] [∀ i, Enc (α i)]
  {n m : Γ.ι → ℕ} {s t : ∀ i, Finset (J i)} {j : ∀ i, J i}

namespace Poly

@[poly] theorem finset_val (hs : Poly Γ s) : Poly Γ fun i => (s i).1 := hs

/-- A set whose elements are listed without repetitions. -/
theorem finset_of_nodup {l : ∀ i, List (J i)} (hl : Poly Γ l) (h : ∀ i, (l i : Multiset (J i)) = (s i).1) : Poly Γ s :=
  (hl.multiset_coe.congr h).of_enc fun _ => rfl

@[poly] theorem finset_empty : Poly Γ fun i => (∅ : Finset (J i)) :=
  (nil (α := J)).of_enc fun _ => by simp [enc_finset]
@[poly] theorem finset_singleton (hj : Poly Γ j) : Poly Γ fun i => ({j i} : Finset (J i)) :=
  (hj.cons nil).of_enc fun _ => by simp [enc_finset, enc_val]
@[poly] theorem finset_univ [∀ i, Enumeration (J i)] [∀ i, Fintype (J i)] (hJ : PolyEnum Γ J) :
    Poly Γ fun i => (univ : Finset (J i)) :=
  finset_of_nodup hJ fun _ => (Multiset.Nodup.ext (Multiset.coe_nodup.2 Enumeration.nodup) univ.2).2 (by simp)

section
variable [∀ i, Enc.Injective (J i)]

/-- A set whose elements are listed. -/
theorem finset_of_list {l : ∀ i, List (J i)} (hl : Poly Γ l) (h : ∀ i x, x ∈ l i ↔ x ∈ s i) : Poly Γ s := by
  classical exact finset_of_nodup hl.list_dedup fun i =>
    (Multiset.Nodup.ext (Multiset.coe_nodup.2 (List.nodup_dedup _)) (s i).2).2 (by simpa using h i)

@[poly] theorem finset_product [∀ i, Enc.Injective (K i)] {u : ∀ i, Finset (K i)} (hs : Poly Γ s) (hu : Poly Γ u) :
    Poly Γ fun i => s i ×ˢ u i := finset_of_list (hs.finset_elems.list_product hu.finset_elems) (by simp)

section
variable {u : ∀ i, Finset (K i)}

@[poly] theorem finset_map {e : ∀ i, K i ↪ J i} (hu : Poly Γ u)
    (he : Poly (Γ.ext K fun i k => k ∈ u i) fun p => e p.1 p.2.1) :
    Poly Γ fun i => (u i).map (e i) := finset_of_list (finset_values (f := fun i => e i) hu he) (by simp)

variable [∀ i, DecidableEq (J i)]

@[poly] theorem finset_image {f : ∀ i, K i → J i} (hu : Poly Γ u)
    (hf : Poly (Γ.ext K fun i k => k ∈ u i) fun p => f p.1 p.2.1) :
    Poly Γ fun i => (u i).image (f i) := finset_of_list (finset_values hu hf) (by simp)
@[poly] theorem finset_biUnion {f : ∀ i, K i → Finset (J i)} (hu : Poly Γ u)
    (hf : Poly (Γ.ext K fun i k => k ∈ u i) fun p => f p.1 p.2.1) : Poly Γ fun i => (u i).biUnion (f i) :=
  finset_of_list (hu.finset_elems.list_flatMap (f := fun i k => elems (f i k)) (onElems (f := f) hf).finset_elems)
    (by simp)
@[poly] theorem finset_sup {f : ∀ i, K i → Finset (J i)} (hu : Poly Γ u)
    (hf : Poly (Γ.ext K fun i k => k ∈ u i) fun p => f p.1 p.2.1) : Poly Γ fun i => (u i).sup (f i) :=
  (hu.finset_biUnion hf).congr fun _ => (sup_eq_biUnion ..).symm
@[poly] theorem finset_smul {G : Γ.ι → Type} [∀ i, SMul (G i) (J i)] {g : ∀ i, G i} (hs : Poly Γ s)
    (hg : Poly (Γ.ext J fun i x => x ∈ s i) fun p => g p.1 • p.2.1) : Poly Γ fun i => g i • s i :=
  finset_image (f := fun i x => g i • x) hs hg

end

variable [∀ i, DecidableEq (J i)]

@[poly] theorem list_toFinset {l : ∀ i, List (J i)} (hl : Poly Γ l) : Poly Γ fun i => (l i).toFinset :=
  finset_of_list hl (by simp)
@[poly] theorem finset_insert (hj : Poly Γ j) (hs : Poly Γ s) : Poly Γ fun i => insert (j i) (s i) :=
  finset_of_list (hj.cons hs.finset_elems) (by simp)
@[poly] theorem finset_union (hs : Poly Γ s) (ht : Poly Γ t) : Poly Γ fun i => s i ∪ t i :=
  finset_of_list (hs.finset_elems.list_append ht.finset_elems) (by simp)
@[poly] theorem finset_compl [∀ i, Enumeration (J i)] [∀ i, Fintype (J i)] (hJ : PolyEnum Γ J) (hs : Poly Γ s) :
    Poly Γ fun i => (s i)ᶜ :=
  (finset_univ hJ).finset_sdiff hs
@[poly] theorem finset_offDiag (hs : Poly Γ s) : Poly Γ fun i => (s i).offDiag :=
  (finset_filter (P := fun _ p => p.1 ≠ p.2) (hs.finset_product hs) (var.fst.ne var.snd)).congr fun _ => by
    ext; simp [and_assoc]

omit [∀ i, DecidableEq (J i)] in
/-- The subsets with `n` elements. -/
@[poly] theorem finset_powersetCard (hn : PolyU Γ n) (hs : Poly Γ s)
    (h : PBd Γ fun i => min ((#(s i) + 1) ^ n i) (2 ^ #(s i))) :
    Poly Γ fun i => powersetCard (n i) (s i) := by
  classical
  refine seq (fun i j => powersetCard j (s i)) (fun i _ x => x.biUnion fun v => (s i \ v).image (insert · v)) hn
    (finset_empty.finset_singleton.congr fun _ => (powersetCard_zero _).symm) (fun i j _ => ?_)
    (var.snd.finset_biUnion ((hs.weaken.weaken.finset_sdiff var).finset_image (var.finset_insert var.weaken)))
    (((Small.subset hs).finset h).mono ?_)
  · ext w
    simp only [mem_powersetCard, mem_biUnion, mem_image, mem_sdiff]
    constructor
    · rintro ⟨h, e⟩
      obtain ⟨a, v, ha, rfl, e'⟩ := card_eq_succ.1 e
      exact ⟨v, ⟨(subset_insert ..).trans h, e'⟩, a, ⟨h (mem_insert_self ..), ha⟩, rfl⟩
    · rintro ⟨v, ⟨h, rfl⟩, a, ⟨ha, ha'⟩, rfl⟩
      exact ⟨insert_subset ha h, card_insert_of_notMem ha'⟩
  · rintro i _ ⟨j, hj, rfl⟩
    refine ⟨?_, fun _ h => (mem_powersetCard.1 h).1⟩
    rw [card_powersetCard]
    exact le_min ((Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) hj))) (Nat.choose_le_two_pow ..)

end

@[poly] theorem finset_disjSum [∀ i, Enc.Injective (α i)] [∀ i, Enc.Injective (J i)] {s : ∀ i, Finset (α i)}
    {u : ∀ i, Finset (J i)} (hs : Poly Γ s) (hu : Poly Γ u) : Poly Γ fun i => (s i).disjSum (u i) :=
  finset_of_list ((hs.finset_elems.list_map (f := fun _ => Sum.inl) var.inl).list_append
    (hu.finset_elems.list_map (f := fun _ => Sum.inr) var.inr)) fun _ x => by cases x <;> simp

/-! ## Intervals -/

@[poly] theorem finset_range (hn : PolyU Γ n) : Poly Γ fun i => range (n i) :=
  finset_of_nodup hn.list_range fun _ => rfl
@[poly] theorem finset_Ico (hm : Poly Γ m) (hn : PolyU Γ n) : Poly Γ fun i => Ico (m i) (n i) :=
  (finset_filter (P := fun i k => m i ≤ k) hn.finset_range (hm.weaken.nat_le var)).congr fun _ => by
    ext
    simp [and_comm]
@[poly] theorem finset_Icc (hm : Poly Γ m) (hn : PolyU Γ n) : Poly Γ fun i => Icc (m i) (n i) :=
  finset_Ico hm hn.un_succ |>.congr fun _ => by
  ext; simp
@[poly] theorem finset_Icc_int {a b : Γ.ι → ℤ} (ha : Poly Γ a) (h : PolyU Γ fun i => (b i + 1 - a i).toNat) :
    Poly Γ fun i => Icc (a i) (b i) :=
  (h.finset_range.finset_map (ha.weaken.int_add var.int_natCast)).congr fun _ => (Int.Icc_eq_finset_map ..).symm

/-! ## Sets of indices -/

variable [∀ i, Enumeration (J i)]

theorem finset_of_mem (hJ : PolyEnum Γ J) (h : Poly (Γ.all J) fun p => p.2.1 ∈ s p.1) : Poly Γ s := by
  classical exact finset_of_nodup (hJ.list_filter (q := fun i j => j ∈ s i)
    (h.extMono fun _ _ _ => trivial).decide) fun i =>
      (Multiset.Nodup.ext (Multiset.coe_nodup.2 (Enumeration.nodup.filter _)) (s i).2).2 (by simp)

variable [∀ i, LinearOrder (J i)] (hJ : PolyEnum Γ J) (hj : Poly Γ j)
  (hle : PolyLE Γ J)
include hJ hj hle

@[poly] theorem finset_Iio [∀ i, LocallyFiniteOrderBot (J i)] : Poly Γ fun i => Iio (j i) :=
  finset_of_mem hJ ((hle.atExt hj.weaken var).not.congr fun _ => by simp)
@[poly] theorem finset_Iic [∀ i, LocallyFiniteOrderBot (J i)] : Poly Γ fun i => Iic (j i) :=
  finset_of_mem hJ ((hle.atExt var hj.weaken).congr fun _ => by simp)
@[poly] theorem finset_Ioi [∀ i, LocallyFiniteOrderTop (J i)] : Poly Γ fun i => Ioi (j i) :=
  finset_of_mem hJ ((hle.atExt var hj.weaken).not.congr fun _ => by simp)

end Poly

/-! ## Sets as index types -/

open Classical Poly in
theorem PolyEnum.powersetCard_of_bd [∀ i, Enumeration (J i)] [∀ i, Enc.Injective (J i)] (hJ : PolyEnum Γ J)
    (hn : Poly Γ n) (h : PBd Γ fun i => ((Enumeration.list : List (J i)).sublists'.filter (·.length ≤ n i)).length) :
    PolyEnum Γ fun i => Set.powersetCard (J i) (n i) := by
  refine (((hJ.filter_sublists' hn h).list_filter (q := fun i u => Decidable.decide (u.length = n i))
    (var.list_length.eq hn.weaken).decide).list_map (f := fun _ => List.toFinset) var.list_toFinset).of_enc fun i => ?_
  refine (congrArg enc ?_).trans (enc_enum_subtype _).symm
  rw [List.filter_filter]
  refine Eq.trans ?_ List.filter_map.symm
  refine congrArg _ (List.filter_congr fun u hu => ?_)
  simp [List.toFinset_card_of_nodup (Enumeration.nodup.sublist (List.mem_sublists'.1 hu))]
  omega

@[poly high] theorem PolyEnum.powersetCard [∀ i, Enumeration (J i)] [∀ i, Enc.Injective (J i)] (hJ : PolyEnum Γ J)
    (hn : Poly Γ n) (h : PBd Γ fun i => 2 ^ Enumeration.card (J i)) :
    PolyEnum Γ fun i => Set.powersetCard (J i) (n i) :=
  powersetCard_of_bd hJ hn (h.of_le fun _ => (List.length_filter_le ..).trans_eq (List.length_sublists' _))

@[poly] theorem PolyEnum.coe_finset {s : ∀ i, Finset (α i)} (hs : Poly Γ s) :
    PolyEnum Γ fun i => s i := hs.finset_elems.of_enc fun _ => by rw [← Sets.map_val_list, enc_map_val]

/-- The functions with values in given sets. -/
@[poly] theorem Poly.finset_piFinset [∀ i, Enumeration (J i)] [∀ i, Fintype (J i)] [∀ i, DecidableEq (J i)]
    [∀ i, Enc.Injective (J i)] {δ : ∀ i, J i → Type} [∀ i j, Enc (δ i j)] [∀ i j, Enc.Injective (δ i j)]
    {t : ∀ i j, Finset (δ i j)} (ht : Poly Γ t) (h : PBd Γ fun i => ∏ j, #(t i j)) :
    Poly Γ fun i => Fintype.piFinset (t i) :=
  have hJ := ht.enum_of_fun
  finset_of_list ((PolyEnum.pi (L := fun i j => t i j) hJ (.coe_finset (ht.weaken.app .var))
    (h.of_le (by simp))).list_map (f := fun _ f j => (f j).1)
      (Poly.var.of_enc fun _ => enc_map_congr fun _ _ => rfl)) fun i f => by
    simpa using ⟨fun ⟨g, e⟩ j => e ▸ (g j).2, fun h => ⟨fun j => ⟨f j, h j⟩, rfl⟩⟩

end QL
