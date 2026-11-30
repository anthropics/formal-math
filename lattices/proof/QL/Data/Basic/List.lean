/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Basic.Loop

/-! # Polynomial time: lists -/

public section

namespace QL

variable {Γ : Ctx} {α β γ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)] {P : ∀ i, α i → Prop}
  {a : ∀ i, α i} {l l' : ∀ i, List (α i)}

namespace Poly

/-! ## Ends and concatenation -/

@[poly] theorem list_head? (hl : Poly Γ l) : Poly Γ fun i => (l i).head? := by poly [List.head?]

@[poly] theorem list_headD (hl : Poly Γ l) (ha : Poly Γ a) : Poly Γ fun i => (l i).headD (a i) :=
  (hl.list_head?.option_getD ha).congr fun _ => by simp

@[poly] theorem list_head {h : ∀ i, l i ≠ []} (hl : Poly Γ l) : Poly Γ fun i => (l i).head (h i) := by
  refine (PolyT.hd hl).congr fun i => ?_
  conv_lhs => rw [← List.cons_head_tail (h i)]
  rfl

@[poly] theorem list_tail (hl : Poly Γ l) : Poly Γ fun i => (l i).tail := by
  refine (PolyT.tl hl).congr fun i => ?_
  dsimp only
  cases l i <;> rfl

@[poly] theorem list_eq_nil (hl : Poly Γ l) : Poly Γ fun i => l i = [] :=
  hl.enc.val_eq_nil.congr fun i => by cases l i <;> simp

@[poly] theorem list_isEmpty (hl : Poly Γ l) : Poly Γ fun i => (l i).isEmpty := by
  exact hl.list_eq_nil.decide.congr fun i => by cases l i <;> simp

@[poly] theorem list_append (hl : Poly Γ l) (hl' : Poly Γ l') : Poly Γ fun i => l i ++ l' i :=
  ((hl.list_reverse.list_reverseAux hl').congr (by simp)).resize
    ((hl.leafCount.add hl'.leafCount).of_le fun _ => (Nat.le_succ _).trans (leafCount_append ..).le)

@[poly] theorem list_concat (hl : Poly Γ l) (ha : Poly Γ a) : Poly Γ fun i => (l i).concat (a i) :=
  (hl.list_append (ha.cons nil)).congr (by simp)

@[poly]
theorem list_getLast? (hl : Poly Γ l) : Poly Γ fun i => (l i).getLast? := hl.list_reverse.list_head?.congr (by simp)

@[poly] theorem list_getLastD (hl : Poly Γ l) (ha : Poly Γ a) : Poly Γ fun i => (l i).getLastD (a i) :=
  (hl.list_getLast?.option_getD ha).congr (by simp)

@[poly] theorem list_dropLast (hl : Poly Γ l) : Poly Γ fun i => (l i).dropLast :=
  hl.list_reverse.list_tail.list_reverse.congr (by simp)

variable {δ : Type}

/-- One member moves from the lists that are left to the reversed result, or an empty list is dropped. -/
private def flattenStep : List (List δ) × List δ → List (List δ) × List δ
  | ([], w) => ([], w)
  | ([] :: r, w) => (r, w)
  | ((a :: u) :: r, w) => (u :: r, a :: w)

private theorem flattenStep_iterate_cons (u : List δ) (r w) :
    flattenStep^[u.length + 1] (u :: r, w) = (r, u.reverse ++ w) := by
  induction u generalizing w <;> simp_all [flattenStep]

private theorem flattenStep_iterate (v : List (List δ)) (w) :
    flattenStep^[v.length + v.flatten.length] (v, w) = ([], v.flatten.reverse ++ w) := by
  induction v generalizing w with
  | nil => simp
  | cons u v ih =>
    have steps : (u :: v).length + (u :: v).flatten.length = v.length + v.flatten.length + (u.length + 1) := by
      simp
      omega
    rw [steps, Function.iterate_add_apply, flattenStep_iterate_cons, ih]
    simp

@[poly] theorem list_flatten {l : ∀ i, List (List (α i))} (hl : Poly Γ l) : Poly Γ fun i => (l i).flatten := by
  have size : PBd Γ fun i => leafCount (l i).flatten := hl.leafCount.of_le fun _ => leafCount_flatten_le _
  have steps : PBd Γ fun i => (l i).length + (l i).flatten.length :=
    (PBd.length hl).add (size.of_le fun _ => (length_lt_leafCount _).le)
  have reversed : Poly Γ fun i => (([] : List (List (α i))), (l i).flatten.reverse) := by
    refine iterate_rest (f := fun _ => flattenStep) (fun _ x => x.1 = []) steps (hl.mk nil)
      (fun i => by simpa using flattenStep_iterate (l i) []) (fun _ => rfl) ?_ (by poly) (by poly [flattenStep])
      (.iterate_add steps (hl.mk nil) (.const 0) ?_)
    · rintro i ⟨_, w⟩ rfl
      rfl
    · rintro i ⟨_ | ⟨_ | _, _⟩, _⟩ <;> simp [flattenStep, QL.leafCount]
      omega
  exact (reversed.snd.list_reverse.congr (by simp)).resize size

/-! ## Maps -/

@[poly] theorem list_map {f : ∀ i, α i → β i} (hl : Poly Γ l)
    (hf : Poly (Γ.ext α fun i x => x ∈ l i) fun p => f p.1 p.2.1) : Poly Γ fun i => (l i).map (f i) := by
  have size : PBd Γ fun i => ((l i).map fun x => leafCount (f i x)).sum + 1 :=
    (PBd.sum_mem (n := fun i x => leafCount (f i x)) hf.leafCount hl.leafCount).add (.const 1)
  refine listRec_sum (g := fun i => List.map (f i)) (I := fun i x => x.Sublist ((l i).map (f i)))
    (fun i y x => f i y :: x) hl nil (fun _ _ _ => rfl) (.of_le size fun i x hx => ?_)
    (fun i v hv => hv.sublist.map _) (by poly)
  exact (leafCount_le_of_sublist hx).trans (by simp [leafCount_list, Function.comp_def])

/-- The length and the members have bounds of their own. -/
theorem list_map_small {f : ∀ i, α i → β i} (hl : Poly Γ l) (hn : PBd Γ fun i => (l i).length)
    (hs : Small Γ α fun i x => x ∈ l i) (hf : Poly (Γ.ext α fun i x => x ∈ l i) fun p => f p.1 p.2.1) :
    Poly Γ fun i => (l i).map (f i) := by
  have member i (p : α i × List (β i)) : (∃ u v, l i = u ++ p.1 :: v ∧ p.2 = v.foldr (f i · :: ·) []) → p.1 ∈ l i :=
    fun ⟨_, _, split, _⟩ => by simp [split]
  refine (foldr' (f := fun i y x => f i y :: x) hl hn nil (cons ?_ var.snd)
    (((hs.image hf).list hn).mono fun i x ⟨u, v, split, state⟩ => ?_)).congr fun _ => List.map_eq_foldr.symm
  · exact hf.atExt (var.fst.resize_small hs.weaken fun p => member _ _ p.2.2) fun p => member _ _ p.2.2
  · simpa [split, state, ← List.map_eq_foldr] using fun y hy => ⟨y, .inr hy, rfl⟩

@[poly] theorem list_flatMap {f : ∀ i, α i → List (β i)} (hl : Poly Γ l)
    (hf : Poly (Γ.ext α fun i x => x ∈ l i) fun p => f p.1 p.2.1) : Poly Γ fun i => (l i).flatMap (f i) :=
  (hl.list_map hf).list_flatten.congr fun _ => List.flatMap_def.symm

@[poly] theorem list_filterMap {f : ∀ i, α i → Option (β i)} (hl : Poly Γ l)
    (hf : Poly (Γ.ext α fun i x => x ∈ l i) fun p => f p.1 p.2.1) : Poly Γ fun i => (l i).filterMap (f i) := by
  refine (foldr_grow (f := fun _ (y : Option _) x => y.elim x (· :: x)) (hl.list_map hf) nil (by poly [Option.elim])
    fun _ _ y => ?_).congr fun i => ?_
  · cases y <;> simp [QL.leafCount]
    omega
  · induction l i with
    | nil => rfl
    | cons x u ih => cases e : f i x <;> simp [e, ← ih]

@[poly] theorem list_findSome? {f : ∀ i, α i → Option (β i)} (hl : Poly Γ l)
    (hf : Poly (Γ.ext α fun i x => x ∈ l i) fun p => f p.1 p.2.1) : Poly Γ fun i => (l i).findSome? (f i) :=
  (hl.list_filterMap hf).list_head?.congr fun _ => List.head?_filterMap

/-! ## Two lists -/

section
variable {k : ∀ i, List (β i)}

@[poly] theorem list_zip (hl : Poly Γ l) (hk : Poly Γ k) : Poly Γ fun i => (l i).zip (k i) := by
  let step i (x : List (β i) × List (α i × β i)) (y : α i) : List (β i) × List (α i × β i) :=
    x.1.casesOn x fun b t => (t, (y, b) :: x.2)
  have fold i (u : List (α i)) : ∀ x, (u.foldl (step i) x).2 = (u.zip x.1).reverse ++ x.2 := by
    induction u with
    | nil => simp
    | cons y u ih => rintro ⟨_ | _, _⟩ <;> simp [step, ih]
  have reversed : Poly Γ fun i => (l i).foldl (step i) (k i, []) := by
    refine foldl_grow hl (hk.mk nil) (by unfold step; poly) ?_
    rintro i ⟨_ | _, _⟩ y <;> simp [step, QL.leafCount]
    omega
  exact reversed.snd.list_reverse.congr fun i => by simp [fold]

@[poly] theorem list_zipWith {f : ∀ i, α i → β i → γ i} (hl : Poly Γ l) (hk : Poly Γ k)
    (hf : Poly (Γ.ext (fun i => α i × β i) fun i x => x ∈ (l i).zip (k i)) fun p => f p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i => List.zipWith (f i) (l i) (k i) :=
  (list_map (f := fun i => (f i).uncurry) (hl.list_zip hk) hf).congr fun _ => List.map_uncurry_zip_eq_zipWith

@[poly] theorem list_product (hl : Poly Γ l) (hk : Poly Γ k) : Poly Γ fun i => l i ×ˢ k i :=
  (hk.let_ (f := fun i u => (l i).flatMap fun x => u.map (Prod.mk x)) (by poly) :)

@[poly] theorem list_sigma {τ : ∀ i, α i → Type} [∀ i x, Enc (τ i x)] {t : ∀ i x, List (τ i x)} (hl : Poly Γ l)
    (ht : Poly (Γ.ext α fun i x => x ∈ l i) fun p => t p.1 p.2.1) : Poly Γ fun i => (l i).sigma (t i) :=
  hl.list_flatMap (f := fun i x => (t i x).map (Sigma.mk x)) (ht.list_map (var.weaken.mk var))

end

/-! ## Searching -/

section
variable {q : ∀ i, α i → Bool} (hl : Poly Γ l) (hq : Poly (Γ.ext α fun i x => x ∈ l i) fun p => q p.1 p.2.1)
include hl hq

@[poly] theorem list_filter : Poly Γ fun i => (l i).filter (q i) :=
  listRec_sublist (g := fun i => List.filter (q i)) (fun i y x => if q i y then y :: x else x) hl (fun _ => rfl)
    (fun _ _ _ => List.filter_cons) (fun _ _ => List.filter_sublist) (by poly)

@[poly] theorem list_find? : Poly Γ fun i => (l i).find? (q i) := (list_filter hl hq).list_head?.congr (by simp)

@[poly] theorem list_any : Poly Γ fun i => (l i).any (q i) :=
  (list_find? hl hq).option_isSome.bool_small.congr fun _ => List.isSome_find?

@[poly] theorem list_all : Poly Γ fun i => (l i).all (q i) :=
  (list_any (q := fun i x => !q i x) hl hq.bool_not).bool_not.congr fun _ => List.all_eq_not_any_not.symm

@[poly] theorem list_takeWhile : Poly Γ fun i => (l i).takeWhile (q i) :=
  listRec_sublist (g := fun i => List.takeWhile (q i)) (fun i y x => if q i y then y :: x else []) hl (fun _ => rfl)
    (fun _ _ _ => List.takeWhile_cons) (fun _ _ => List.takeWhile_sublist _) (by poly)

end

@[poly] theorem list_forall (hl : Poly Γ l) (hP : Poly (Γ.ext α fun i x => x ∈ l i) fun p => P p.1 p.2.1) :
    Poly Γ fun i => ∀ x ∈ l i, P i x := by
  classical exact (list_all (q := fun i x => Decidable.decide (P i x)) hl hP.decide).eq_true.congr (by simp)

@[poly high] theorem list_exists (hl : Poly Γ l) (hP : Poly (Γ.ext α fun i x => x ∈ l i) fun p => P p.1 p.2.1) :
    Poly Γ fun i => ∃ x ∈ l i, P i x := by
  classical exact (list_any (q := fun i x => Decidable.decide (P i x)) hl hP.decide).eq_true.congr (by simp)

/-! ## Sums -/

/-- A sum of at most `n i` terms, with bounds for the sizes of the terms and of the partial sums. -/
theorem list_sum_small [∀ i, AddMonoid (α i)] {n : Γ.ι → ℕ} (hl : Poly Γ l) (hn : PBd Γ n)
    (few : ∀ i, (l i).length ≤ n i) (zero : Poly Γ fun i => (0 : α i))
    (add : Poly (Γ.all fun i => α i × α i) fun p => p.2.1.1 + p.2.1.2) (terms : Small Γ α P) (e : ∀ i, ∀ y ∈ l i, P i y)
    (sums : Small Γ α fun i x => ∃ u : List (α i), u.length ≤ n i ∧ (∀ y ∈ u, P i y) ∧ x = u.sum) :
    Poly Γ fun i => (l i).sum := by
  have states : Small Γ α fun i x => ∃ u v, l i = u ++ v ∧ x = u.foldl (· + ·) 0 :=
    sums.mono fun i x ⟨u, v, split, hx⟩ => ⟨u, (List.IsPrefix.length_le ⟨v, split.symm⟩).trans (few i),
      fun y hy => e i y (by simp [split, hy]), hx.trans List.sum_eq_foldl.symm⟩
  refine (foldl_of_length hl (hn.of_le few) zero (atExt₂ (fun _ => (· + ·)) add (var.fst.resize_small states.weaken ?_)
    (var.snd.resize_small terms.weaken ?_)) states).congr fun _ => List.sum_eq_foldl.symm
  · exact fun ⟨_, _, u, _, split, state⟩ => ⟨u, _, split, state⟩
  · exact fun ⟨i, _, _, _, split, _⟩ => e i _ (by simp [split])

end Poly

end QL
