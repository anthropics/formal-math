/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Basic.Unary
public import QL.Tree.Prefix
public import Mathlib.Data.List.Sigma

/-! # Polynomial time: equality of objects, and lists whose members are compared -/

public section

namespace QL

open QL.BinaryTree

variable {Γ : Ctx} {α β : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] {a a' : ∀ i, α i} {b : ∀ i, β i}
  {l l' : ∀ i, List (α i)}

namespace Poly

/-! ## Equality -/

@[poly] theorem val_prefixCode {t : Γ.ι → BinaryTree} (ht : Poly Γ t) : Poly Γ fun i => (t i).prefixCode := by
  have steps : PBd Γ fun i => (t i).prefixCode.length :=
    ((PBd.const 2).mul ht.leafCount).of_le fun i => (Nat.le_succ _).trans (length_prefixCode _).le
  have step : Poly (.of (List BinaryTree × List Bool)) prefixCodeStep := by poly [prefixCodeStep]
  have reversed : Poly Γ fun i => (([] : List BinaryTree), (t i).prefixCode.reverse) := by
    refine iterate_rest (f := fun _ => prefixCodeStep) (s := fun i => ([t i], [])) (fun _ x => x.1 = []) steps (by poly)
      (fun i => by simp [prefixCodeStep_iterate]) (fun _ => rfl) (fun _ x h => ite_eq_left h) (by poly) (step.call var)
      (.iterate_add steps (by poly) (.const 2) ?_)
    rintro - ⟨_ | ⟨_ | _, _⟩, _⟩ <;> simp [prefixCodeStep, QL.leafCount, enc_val] <;> omega
  refine (reversed.snd.list_reverse.congr (by simp)).resize (((PBd.two_pow 2).succ_mul ht.leafCount).of_le fun i => ?_)
  have := leafCount_bits_le (t i).prefixCode
  have := length_prefixCode (t i)
  simp only [QL.leafCount, enc_val] at *
  omega

@[poly] theorem un_leafCount (ha : Poly Γ a) : PolyU Γ fun i => QL.leafCount (a i) :=
  resize ((un_countP (q := fun _ x => !x) ha.enc.val_prefixCode var.bool_not).congr fun _ => by simp [count_prefixCode])
    ha.leafCount.leafCount_un

theorem enc_eq (ha : Poly Γ a) (hb : Poly Γ b) : Poly Γ fun i => QL.enc (a i) = QL.enc (b i) :=
  (list_all (q := fun _ p => !xor p.1 p.2) (ha.enc.val_prefixCode.list_zip hb.enc.val_prefixCode)
    (by poly)).eq_true.congr fun _ => by simpa using all_zip_prefixCode

section
variable [∀ i, Enc.Injective (α i)]

@[poly low] theorem eq (ha : Poly Γ a) (ha' : Poly Γ a') : Poly Γ fun i => a i = a' i :=
  (ha.enc_eq ha').congr fun _ => propext Enc.Injective.inj.eq_iff

@[poly] theorem ne (ha : Poly Γ a) (ha' : Poly Γ a') : Poly Γ fun i => a i ≠ a' i := (ha.eq ha').not

@[poly] theorem list_mem (ha : Poly Γ a) (hl : Poly Γ l) : Poly Γ fun i => a i ∈ l i :=
  (ha.let_ (f := fun i y => ∃ x ∈ l i, x = y) (by poly)).congr (by simp)

@[poly] theorem list_subset (hl : Poly Γ l) (hl' : Poly Γ l') : Poly Γ fun i => l i ⊆ l' i :=
  hl'.let_ (f := fun i u => l i ⊆ u) (list_forall hl.weaken (by poly))

@[poly] theorem list_nodup (hl : Poly Γ l) : Poly Γ fun i => (l i).Nodup := list_pairwise hl (by poly)

@[poly] theorem list_dedup [∀ i, DecidableEq (α i)] (hl : Poly Γ l) : Poly Γ fun i => (l i).dedup :=
  listRec_sublist (g := fun _ => List.dedup) (fun _ y x => if y ∈ x then x else y :: x) hl (fun _ => rfl)
    (fun _ _ _ => List.dedup_cons' ..) (fun _ => List.dedup_sublist) (by poly)

@[poly] theorem list_dlookup {δ : ∀ i, α i → Type} [∀ i a, Enc (δ i a)] [∀ i, DecidableEq (α i)]
    {l : ∀ i, List (Σ a, δ i a)} (ha : Poly Γ a) (hl : Poly Γ l) :
    Poly Γ fun i => (l i).dlookup (a i) := by
  refine (option_map (f := fun _ e => QL.enc e.2) (list_find? (q := fun i e => Decidable.decide (a i = e.1)) hl
    (ha.weaken.eq var.sigma_fst).decide) var.sigma_snd.enc).of_enc fun i => ?_
  induction l i with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨b, d⟩ := e
    by_cases h : a i = b
    · subst h
      simp
      rfl
    · simpa [List.dlookup_cons_ne _ ⟨b, d⟩ h, h] using ih

variable [∀ i, BEq (α i)] [∀ i, LawfulBEq (α i)]

@[poly] theorem beq (ha : Poly Γ a) (ha' : Poly Γ a') : Poly Γ fun i => a i == a' i := by
  classical exact (ha.eq ha').decide.congr fun _ => by grind

@[poly] theorem bne (ha : Poly Γ a) (ha' : Poly Γ a') : Poly Γ fun i => a i != a' i := (ha.beq ha').bool_not

@[poly] theorem list_erase (hl : Poly Γ l) (ha : Poly Γ a) : Poly Γ fun i => (l i).erase (a i) := by
  have around : Poly Γ fun i => (l i).takeWhile (· != a i) ++ ((l i).dropWhile (· != a i)).tail := by poly
  refine around.congr fun i => ?_
  induction l i with
  | nil => rfl
  | cons x u ih => by_cases x = a i <;> simp [*]

@[poly] theorem list_lookup {k : ∀ i, List (α i × β i)} (ha : Poly Γ a) (hk : Poly Γ k) :
    Poly Γ fun i => (k i).lookup (a i) := by
  have found : Poly Γ fun i => ((k i).find? fun p => a i == p.1).map Prod.snd := by poly
  exact found.congr fun i => by induction k i <;> grind

@[poly] theorem un_count (ha : Poly Γ a) (hl : Poly Γ l) : PolyU Γ fun i => (l i).count (a i) :=
  ha.let_ (f := fun i y => UnaryNumber.mk ((l i).count y)) (by poly [List.count])

@[poly] theorem un_idxOf (ha : Poly Γ a) (hl : Poly Γ l) : PolyU Γ fun i => (l i).idxOf (a i) :=
  ha.let_ (f := fun i y => UnaryNumber.mk ((l i).idxOf y)) (by poly [List.idxOf])

end

/-! ## The lexicographic order -/

private theorem le_iff_find? {δ : Type} [LinearOrder δ] (l l' : List δ) :
    l ≤ l' ↔ ((l.zip l').find? fun p => ¬(p.1 ≤ p.2 ∧ p.2 ≤ p.1)).elim (l.length ≤ l'.length) fun p => p.1 ≤ p.2 := by
  rw [← not_lt]
  induction l generalizing l' with
  | nil => simp
  | cons a l ih =>
    rcases l' with _ | ⟨b, l'⟩
    · simp
    · obtain rfl | ne := eq_or_ne a b
      · simpa [List.cons_lt_cons_iff, -not_lt] using ih l'
      · have differ : ¬(a ≤ b ∧ b ≤ a) := fun h => ne (le_antisymm h.1 h.2)
        rw [List.zip_cons_cons, List.find?_cons_of_pos (by exact decide_eq_true differ), List.cons_lt_cons_iff]
        simp [ne.symm]

theorem list_le [∀ i, LinearOrder (α i)] (hl : Poly Γ l) (hl' : Poly Γ l') (hle : PolyLE Γ α) :
    Poly Γ fun i => l i ≤ l' i := by
  have first := (hl.list_zip hl').list_find? (q := fun _ p => ¬(p.1 ≤ p.2 ∧ p.2 ≤ p.1))
    ((hle.atExt var.fst var.snd).and' (hle.atExt var.snd var.fst)).not.decide
  exact (first.option_elim (hl.un_length.un_le hl'.un_length).weakenSub (hle.atExt var.fst var.snd)).congr_iff
    fun _ => (le_iff_find? ..).symm

theorem bits_le {l l' : Γ.ι → List Bool} (hl : Poly Γ l) (hl' : Poly Γ l') : Poly Γ fun i => l i ≤ l' i :=
  hl.list_le hl' ((var.fst.bool_not.bool_or var.snd).eq_true.congr fun p => by
    obtain ⟨_, ⟨_ | _, _ | _⟩, _⟩ := p <;> simp)

/-! ## Sorting, least and greatest members -/

variable {r : ∀ i, α i → α i → Prop} [∀ i, DecidableRel (r i)]

@[poly] theorem list_orderedInsert (ha : Poly Γ a) (hl : Poly Γ l)
    (hr : Poly (Γ.ext α fun i x => x ∈ l i) fun p => r p.1 (a p.1) p.2.1) :
    Poly Γ fun i => (l i).orderedInsert (r i) (a i) := by poly [List.orderedInsert_eq_take_drop]

@[poly] theorem list_insertionSort (hl : Poly Γ l)
    (hr : Poly (Γ.ext (fun i => α i × α i) fun i x => x.1 ∈ l i ∧ x.2 ∈ l i) fun p => r p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i => (l i).insertionSort (r i) := by
  have fold i (v : List (α i)) : v.foldr (List.orderedInsert (r i)) [] = v.insertionSort (r i) := by
    induction v <;> simp [*]
  have perm i v : (List.foldr (List.orderedInsert (r i)) [] v).Perm v := fold i v ▸ List.perm_insertionSort ..
  refine (foldr hl nil (list_orderedInsert var.fst var.snd ?_) (.of_le hl.leafCount ?_)).congr fun i => fold i _
  · refine feed₂ (f := r) hr Ctx.Le.refl.ext⁺ var.weaken.fst var fun p => ?_
    obtain ⟨u, v, split, sorted⟩ := p.1.2.2
    have later : p.2.1 ∈ v := (perm _ v).subset (sorted ▸ p.2.2)
    simp [split, later]
  · rintro i _ ⟨u, v, split, rfl⟩
    rw [leafCount_perm (perm i v), split]
    exact leafCount_le_of_sublist (List.sublist_append_right ..)

private theorem list_argAux (hl : Poly Γ l)
    (hr : Poly (Γ.ext (fun i => α i × α i) fun i x => x.1 ∈ l i ∧ x.2 ∈ l i) fun p => r p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i => (l i).foldl (List.argAux (r i)) .none := by
  refine foldl_inv (fun i _ o => ∀ x ∈ o, x ∈ l i) hl none (by simp) ?_
    ((Small.mem hl).option.mono fun _ _ ⟨_, _, h⟩ => h) (optionCases var.fst (by poly) (ite' ?_ (by poly) (by poly)))
  · rintro i u y v (_ | x) split best <;> grind [List.argAux]
  · refine feed₂ (f := r) hr Ctx.Le.refl.ext⁺ var.weaken.snd var fun p => ?_
    obtain ⟨u, v, split, best⟩ := p.1.2.2
    exact ⟨by simp [split], best _ p.2.2⟩

variable {δ : Γ.ι → Type} [∀ i, Preorder (δ i)] [∀ i, DecidableLT (δ i)] {f : ∀ i, α i → δ i} (hl : Poly Γ l)
  (hf : Poly (Γ.ext (fun i => α i × α i) fun i x => x.1 ∈ l i ∧ x.2 ∈ l i) fun p => f p.1 p.2.1.1 < f p.1 p.2.1.2)
include hl hf

@[poly] theorem list_argmin : Poly Γ fun i => (l i).argmin (f i) := list_argAux (r := fun i x y => f i x < f i y) hl hf

@[poly] theorem list_argmax : Poly Γ fun i => (l i).argmax (f i) :=
  list_argAux (r := fun i x y => f i y < f i x) hl (extSwap (f := fun i x y => f i x < f i y) hf fun _ _ => And.symm)

end Poly

end QL
