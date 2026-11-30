/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Basic.List
import QL.Comb.List.Basic

/-! # Polynomial time: numbers in unary, as counts and positions in lists -/

public section

namespace QL

open QL.BinaryTree

variable {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {a : ∀ i, α i} {l : ∀ i, List (α i)} {m n : Γ.ι → ℕ}

namespace Poly

@[poly] theorem un_length (hl : Poly Γ l) : PolyU Γ fun i => (l i).length :=
  have units : Poly Γ fun i => (l i).map fun _ => () := by poly
  (units.of_enc fun _ => by simp [enc_replicate_unit]).resize
    (hl.leafCount.of_le fun i => (size_ofUnary _).trans_le (length_lt_leafCount (l i)))

@[poly] theorem list_replicate (hn : PolyU Γ n) (ha : Poly Γ a) : Poly Γ fun i => List.replicate (n i) (a i) :=
  (ha.let_ (f := fun i x => (List.replicate (n i) ()).map fun _ => x) (by poly [hn.un_units])).congr (by simp)

theorem list_take_un (hn : PolyU Γ n) (hl : Poly Γ l) : Poly Γ fun i => (l i).take (n i) :=
  resize ((list_map (f := fun _ => Prod.fst) (hl.list_zip hn.un_units) var.fst).congr fun i => by
    apply List.ext_getElem <;> simp [min_comm])
    (hl.leafCount.of_le fun _ => leafCount_le_of_sublist (List.take_sublist ..))

@[poly] theorem list_takeD (hn : PolyU Γ n) (hl : Poly Γ l) (ha : Poly Γ a) :
    Poly Γ fun i => (l i).takeD (n i) (a i) :=
  (list_take_un hn (hl.list_append (list_replicate hn ha))).congr fun _ => (List.takeD_eq_take_append ..).symm

theorem list_drop_un (hn : PolyU Γ n) (hl : Poly Γ l) : Poly Γ fun i => (l i).drop (n i) := by
  refine ((iterate_add (f := fun _ => List.tail) hn hl var.list_tail (.const 0)
    fun _ x => leafCount_le_of_sublist x.tail_sublist).congr fun i => ?_).resize
    (hl.leafCount.of_le fun _ => leafCount_le_of_sublist (List.drop_sublist ..))
  induction n i <;> simp [Function.iterate_succ_apply', -Function.iterate_succ, *]

theorem list_getElem?_un (hl : Poly Γ l) (hn : PolyU Γ n) : Poly Γ fun i => (l i)[n i]? :=
  (list_drop_un hn hl).list_head?.congr (by simp)

@[poly] theorem un_add (hm : PolyU Γ m) (hn : PolyU Γ n) : PolyU Γ fun i => m i + n i := by
  refine ((hm.un_units.list_append hn.un_units).of_enc fun _ => ?_).resize
    ((hm.leafCount.add hn.leafCount).of_le fun _ => ?_)
  · rw [← List.replicate_add, enc_replicate_unit, enc_un]
  · simp [QL.leafCount]
    omega

@[poly] theorem un_sub (hm : PolyU Γ m) (hn : PolyU Γ n) : PolyU Γ fun i => m i - n i := by
  refine ((list_drop_un hn hm.un_units).of_enc fun _ => ?_).resize (hm.leafCount.of_le fun _ => by simp [QL.leafCount])
  rw [List.drop_replicate, enc_replicate_unit, enc_un]

theorem un_le (hm : PolyU Γ m) (hn : PolyU Γ n) : Poly Γ fun i => m i ≤ n i :=
  (list_drop_un hn hm.un_units).list_eq_nil.congr (by simp [Nat.sub_eq_zero_iff_le])

@[poly] theorem un_sum {f : ∀ i, α i → ℕ} (hl : Poly Γ l)
    (hf : PolyU (Γ.ext α fun i x => x ∈ l i) fun p => f p.1 p.2.1) : PolyU Γ fun i => ((l i).map (f i)).sum := by
  refine (list_flatMap (f := fun i x => List.replicate (f i x) ()) hl hf.un_units).of_enc fun i => ?_
  have units (u : List (α i)) : (u.flatMap fun x => .replicate (f i x) ()) = .replicate (u.map (f i)).sum () := by
    induction u <;> simp [*]
  rw [units, enc_replicate_unit, enc_un]

@[poly] theorem un_mul (hm : PolyU Γ m) (hn : PolyU Γ n) : PolyU Γ fun i => m i * n i := by
  refine ((list_replicate hm hn.un_units).list_flatten.of_enc (by simp [enc_replicate_unit])).resize
    ((hm.leafCount.mul hn.leafCount).of_le fun _ => ?_)
  simp [QL.leafCount, add_mul, mul_add]
  omega

@[local poly] private theorem un_dec {u : Γ.ι → UnaryNumber} (h : Poly Γ u) : PolyU Γ fun i => (u i).n.pred := by
  refine (PolyT.tl h).congr fun i => ?_
  dsimp only
  rcases u i with ⟨_ | _⟩ <;> rfl

/-- The numbers are counted down from `n i` and put in front of the list. -/
theorem un_range (hn : PolyU Γ n) : Poly Γ fun i => (List.range (n i)).map UnaryNumber.mk := by
  have number := Small.un hn.bd
  have pair : Poly Γ fun i => (UnaryNumber.mk (n i - n i), (List.range' (n i - n i) (n i)).map UnaryNumber.mk) := by
    refine seq (fun i j => (UnaryNumber.mk (n i - j), (List.range' (n i - j) j).map UnaryNumber.mk))
      (fun _ _ x => (⟨x.1.n.pred⟩, ⟨x.1.n.pred⟩ :: x.2)) hn (hn.mk nil) (fun i j hj => ?_) (by poly)
      ((number.prod (number.list hn.bd)).mono ?_)
    · rw [List.range'_succ, show n i - (j + 1) + 1 = n i - j by omega]
      rfl
    · rintro i _ ⟨j, hj, rfl⟩
      simp only [List.forall_mem_map, List.mem_range'_1, List.length_map, List.length_range']
      exact ⟨Nat.sub_le .., hj, fun _ _ => by omega⟩
  exact (pair.snd.congr (by simp [List.range_eq_range'])).resize_small (number.list hn.bd)
    fun i => by simpa using fun _ h => h.le

theorem small_range (hn : PolyU Γ n) :
    Small Γ (fun _ => UnaryNumber) fun i u => u ∈ (List.range (n i)).map UnaryNumber.mk := by
  refine (Small.un hn.bd).mono fun _ _ h => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  exact (List.mem_range.1 hj).le

theorem map_range {f : ∀ i, ℕ → α i} (hn : PolyU Γ n)
    (hf : Poly (Γ.ext (fun _ => UnaryNumber) fun i k => k.n < n i) fun p => f p.1 p.2.1.n) :
    Poly Γ fun i => (List.range (n i)).map (f i) :=
  (hn.un_range.list_map_small (f := fun i k => f i k.n) (hn.bd.of_le (by simp)) (small_range hn)
    (hf.extMono fun _ _ h => by
      obtain ⟨_, h', rfl⟩ := List.mem_map.1 h; exact List.mem_range.1 h')).congr fun _ => List.map_map ..

/-- All states of a sequence. -/
theorem list_seq (S : ∀ i, ℕ → α i) (f : ∀ i, ℕ → α i → α i) (hn : PolyU Γ n) (hs : Poly Γ fun i => S i 0)
    (hS : ∀ i, ∀ j < n i, S i (j + 1) = f i j (S i j))
    (hf : Poly (Γ.ext (fun i => UnaryNumber × α i) fun i p => p.1.n < n i ∧ p.2 = S i p.1.n) fun p =>
      f p.1 p.2.1.1.n p.2.1.2) (small : Small Γ α fun i x => ∃ j ≤ n i, x = S i j) :
      Poly Γ fun i => (List.range (n i)).map (S i) := by
  let recorded i j := (S i j, ((List.range j).map (S i)).reverse)
  have last : Poly Γ fun i => recorded i (n i) := by
    refine seq recorded (fun i j x => (f i j x.1, x.1 :: x.2)) hn (hs.mk nil)
      (fun i j hj => by simp [recorded, List.range_succ, hS i j hj]) (mk ?_ (by poly))
      ((small.prod (small.list hn.bd)).mono ?_)
    · refine feed₂ (f := fun i (u : UnaryNumber) => f i u.n) hf Ctx.Le.refl.ext
        (var.fst.resize_small (Small.un hn.bd).weaken fun p => ?_) (var.snd.fst.resize_small small.weaken fun p => ?_)
        fun p => ?_
      all_goals obtain ⟨before, state⟩ := p.2.2
      exacts [before.le, ⟨_, before.le, congrArg Prod.fst state⟩, ⟨before, congrArg Prod.fst state⟩]
    · rintro i _ ⟨j, hj, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, by simpa [recorded], by simpa [recorded] using fun k hk => ⟨k, by omega, rfl⟩⟩
  exact last.snd.list_reverse.congr (by simp [recorded])

@[poly] theorem list_iterate {f : ∀ i, α i → α i} (hn : PolyU Γ n) (ha : Poly Γ a)
    (hf : Poly (Γ.ext α fun i x => ∃ j < n i, x = (f i)^[j] (a i)) fun p => f p.1 p.2.1)
    (small : Small Γ α fun i x => ∃ j ≤ n i, x = (f i)^[j] (a i)) : Poly Γ fun i => List.iterate (f i) (a i) (n i) :=
  (list_seq (fun i j => (f i)^[j] (a i)) (fun i _ => f i) hn ha (fun _ _ _ => Function.iterate_succ_apply' ..)
    (hf.atExt var.snd fun p => ⟨_, p.2.2⟩) small).congr fun _ => List.range_map_iterate ..

/-- One part of the list for each position `j ≤ (l i).length`. -/
private theorem list_parts (part : ∀ i, ℕ → List (α i)) (hl : Poly Γ l) (sub : ∀ i j, (part i j).Sublist (l i))
    (hf : Poly (Γ.ext (fun _ => UnaryNumber) fun i u => u.n < (l i).length + 1) fun p => part p.1 p.2.1.n) :
    Poly Γ fun i => (List.range ((l i).length + 1)).map (part i) :=
  map_range hl.un_length.un_succ (hf.resize_small (Small.sublist hl).weaken fun _ => sub ..)

@[poly] theorem list_tails (hl : Poly Γ l) : Poly Γ fun i => (l i).tails := by
  refine (list_parts (fun i j => (l i).drop j) hl (fun _ _ => List.drop_sublist ..) (list_drop_un var hl.weaken)).congr
    fun i => ?_
  induction l i <;> simp_all [List.range_succ_eq_map, Function.comp_def]

@[poly] theorem list_inits (hl : Poly Γ l) : Poly Γ fun i => (l i).inits := by
  refine (list_parts (fun i j => (l i).take j) hl (fun _ _ => List.take_sublist ..) (list_take_un var hl.weaken)).congr
    fun i => ?_
  induction l i with
  | nil => rfl
  | cons x u ih => simp [List.range_succ_eq_map (n := u.length + 1), Function.comp_def, ← ih]

section
variable {q : ∀ i, α i → Bool} (hl : Poly Γ l) (hq : Poly (Γ.ext α fun i x => x ∈ l i) fun p => q p.1 p.2.1)
include hl hq

@[poly] theorem list_dropWhile : Poly Γ fun i => (l i).dropWhile (q i) :=
  (list_drop_un (list_takeWhile hl hq).un_length hl).congr fun i => by
    induction l i <;> grind [List.takeWhile, List.dropWhile]

@[poly] theorem un_countP : PolyU Γ fun i => (l i).countP (q i) :=
  (list_filter hl hq).un_length.congr fun _ => by simp [List.countP_eq_length_filter]

@[poly] theorem un_findIdx : PolyU Γ fun i => (l i).findIdx (q i) := by
  refine (list_takeWhile (q := fun i x => !q i x) hl hq.bool_not).un_length.congr fun i => congrArg UnaryNumber.mk ?_
  dsimp only
  induction l i <;> grind [List.takeWhile]

end

@[poly] theorem list_pairwise {r : ∀ i, α i → α i → Prop} (hl : Poly Γ l)
    (hr : Poly (Γ.ext (fun i => α i × α i) fun i x => x.1 ∈ l i ∧ x.2 ∈ l i) fun p => r p.1 p.2.1.1 p.2.1.2) :
    Poly Γ fun i => (l i).Pairwise (r i) := by
  have tail_sub {i} {p : α i × List (α i)} (h : p ∈ (l i).zip (l i).tails.tail) : p.2.Sublist (l i) :=
    ((List.mem_tails _ _).1 (List.mem_of_mem_tail (List.of_mem_zip h).2)).sublist
  have against_later : Poly (Γ.ext (fun i => α i × List (α i)) fun i p => p ∈ (l i).zip (l i).tails.tail)
      fun p => ∀ y ∈ p.2.1.2, r p.1 p.2.1.1 y :=
    list_forall (var.snd.resize_small (Small.sublist hl).weaken fun p => tail_sub p.2.2)
      (feed₂ (f := r) hr Ctx.Le.refl.ext⁺ var.weaken.fst var
        fun p => ⟨(List.of_mem_zip p.1.2.2).1, (tail_sub p.1.2.2).subset p.2.2⟩)
  refine (list_forall (P := fun i p => ∀ y ∈ p.2, r i p.1 y) (hl.list_zip hl.list_tails.list_tail) against_later).congr
    fun i => ?_
  induction l i with
  | nil => simp
  | cons x u ih => cases u <;> simp_all

/-- The least number that passes a test. -/
@[poly] theorem un_natFind {T : Γ.ι → ℕ → Prop} [∀ i, DecidablePred (T i)] {h : ∀ i, ∃ j, T i j}
    (hn : PBd Γ fun i => Nat.find (h i))
    (hT : Poly (Γ.ext (fun _ => UnaryNumber) fun i u => u.n ≤ Nat.find (h i)) fun p => T p.1 p.2.1.n) :
    PolyU Γ fun i => Nat.find (h i) := by
  refine loop (fun i u => if T i u.n then .inr u else .inl ⟨u.n + 1⟩) (fun _ j => ⟨j⟩) hn (const _) (fun _ _ hj => hj)
    (.un hn) (fun i _ hj => ?_) (fun i => ?_) (hT.ite' var.inr var.un_succ.inl)
  · exact ite_eq_right (Nat.find_min (h i) hj)
  · exact ite_eq_left (Nat.find_spec (h i))

theorem un_sInf {T : Γ.ι → ℕ → Prop} (h : ∀ i, ∃ k, T i k) (hn : PBd Γ fun i => sInf {k | T i k})
    (hT : Poly (Γ.ext (fun _ => UnaryNumber) fun i u => u.n ≤ sInf {k | T i k}) fun p => T p.1 p.2.1.n) :
    PolyU Γ fun i => sInf {k | T i k} := by
  classical
  have least i : sInf {k | T i k} = Nat.find (h i) := Nat.sInf_def (h i)
  refine (un_natFind (hn.of_le fun i => (least i).ge) ?_).congr fun i => congrArg _ (least i).symm
  exact hT.extMono fun i u (hu : u.n ≤ Nat.find (h i)) =>
    hu.trans (least i).ge

end Poly

end QL
