/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Cited.MV13.Time
public import QL.Cited.MV13.Arrays
import QL.Poly.Tactic.Reuse.Keep
import QL.Data.Sizes.Rules
import Mathlib.Data.List.ReduceOption
import QL.Algo.Lattice.Rat.Plane
import QL.Run.Long.Rules.Shared
import QL.Run.Memory.Passes
import QL.Run.Long.Rules.Cases
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Paced.Loops
public import QL.Run.Memory.Queue

/-! # Time and memory of Algorithm 4 of Micciancio and Voulgaris

On arrays and a priority queue, the time is `4ⁿ` and the memory `2ⁿ`. -/

public section

namespace QL.MV13

open Voronoi Matrix Poly Pointwise
open Alg (Sure step)

variable {Γ : Ctx} {B : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T C n k h : Γ.ι → ℕ} {n' : ℕ} {S : Γ.ι → Interface}
  [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] {ans : ∀ i, AllowedAnswers (S i)}
  {Q : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℚ} {V : ∀ i, List (Fin (n i) → ℤ)} {t : ∀ i, Fin (n i) → ℤ}

/-! ## Indices and entries -/

private theorem slot_eq (k : ℕ) (y : Fin n' → ℤ) :
    slot k y = ((List.range k).map fun j => decide ((List.ofFn y).getD j 0 % 2 = 1)).foldr Nat.bit 0 := by
  have bits {k : ℕ} (f : ℕ → Bool) : Nat.ofBits (fun i : Fin k => f i) = ((List.range k).map f).foldr Nat.bit 0 := by
    induction k generalizing f with
    | zero => rfl
    | succ k ih =>
      rw [Nat.ofBits_succ, List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons, Nat.bit_val, ← ih]
      rfl
  rw [← bits]
  refine congrArg Nat.ofBits (funext fun i => ?_)
  split <;> simp [*]

@[poly] private theorem poly_slot (hk : PolyU Γ k) (ht : Poly Γ t) : Poly Γ fun i => slot (k i) (t i) :=
  (nat_ofBits (by poly)).congr fun _ => (slot_eq ..).symm

@[poly] private theorem poly_all {o : ∀ i, Option (Fin (n i) → ℤ)} {p : ∀ i, (Fin (n i) → ℤ) → Bool} (ho : Poly Γ o)
    (hp : Poly (Γ.ext _ fun i a => o i = .some a) fun x => p x.1 x.2.1) : Poly Γ fun i => (o i).all (p i) :=
  (ho.option_elim (.const true) hp).congr fun i => by cases o i <;> rfl

derive_poly shorter

section Given

variable {k : ∀ i, Fin (n i)} (H : GivenCell Γ B M Q V k)
include H

private theorem GivenCell.unary : PolyU Γ fun i => (k i).1 := H.form.index H.index

local_rules [weaken] GivenCell

end Given

/-! ## Enumeration on arrays -/

section Cells

variable {ok : ∀ i, (Fin (n i) → ℤ) → Prop} {okK : Γ.ι → ℚ → Prop} {j m : Γ.ι → ℕ} {u y : ∀ i, Fin (n i) → ℤ}

local notation "onCells" => fun i => AllowedAnswers.add (ans i) (answers (ok i))

section Outputs

variable {S : Interface} {ans : AllowedAnswers S} {ok : (Fin n' → ℤ) → Prop} {okK : ℚ → Prop}
  {Q : Matrix (Fin n') (Fin n') ℚ} {V : List (Fin n' → ℤ)} {t : Fin n' → ℤ} {j j' k h : ℕ}

private theorem sure_vEnumAt : (vEnumAt ok okK Q k V t).Sure (ans.add (answers ok)) fun A =>
    A.length = 2 ^ k ∧ ∀ a ∈ A.reduceOption, ok a := by
  rintro A ⟨_, -, _, -, _, -, _, -, _, -, out⟩
  exact sure_readTable A out

private theorem sure_vRelevantAt {g} {k : Fin n'} :
    (vRelevantAt ok okK Q h g k V).Sure (ans.add (answers ok)) (Classes Q (unitFlag _ (k + 1))) := by
  rintro _ ⟨_, -, _, -, _, classes, rfl⟩
  exact classes

private theorem out_enumAt {c c' : Hid ℕ} (o : (enumAt ok okK Q k V c).Out (ans.add (answers ok)) (.inl c')) :
    c.val < 2 ^ k ∧ c' = ⟨c.val + 1⟩ := by
  obtain ⟨_, -, _ | u, -, o⟩ := o
  · cases o
  · obtain ⟨_, lt, _, -, ⟨⟩⟩ := o
    exact ⟨lt, rfl⟩

private theorem out_layerAt {k : Fin n'} {β} (o : (layerAt ok okK Q h k β V j).Out (ans.add (answers ok)) (.inl j')) :
    j ≤ h ∧ j' = j + 1 := by
  obtain ⟨_, -, _, -, o⟩ := Alg.out_step_bind.1 o
  dsimp only at o
  split at o
  · obtain ⟨_, le, _, -, _, -, ⟨⟩⟩ := o
    exact ⟨le, rfl⟩
  · cases o

end Outputs

section Short

variable {S : Interface} [SigBig S] {ans : AllowedAnswers (S ⊞ Ops n')} {ok : (Fin n' → ℤ) → Prop} {okK : ℚ → Prop}
  {Q : Matrix (Fin n') (Fin n') ℚ} {j k : ℕ} {u y : Fin n' → ℤ}

private theorem short_op {q : (Ops n').Query} : (Alg.op (D := Ops n') q).Asks ans SigBig.Small := by
  rcases q with (_ | _) | _ <;> exact .ask ⟨rfl, fun _ => rfl⟩

private theorem short_cell : (cell j).Asks ans SigBig.Small := by walk [cell, short_op]

private theorem short_enter : (enter ok okK Q k y).Asks ans SigBig.Small := by walk [enter, claim, put, short_op]

private theorem short_relaxAt : (relaxAt ok okK Q k u y).Asks ans SigBig.Small := by
  walk [relaxAt, short_cell, short_enter]

private theorem short_improveAt : (improveAt Q k y).Asks ans SigBig.Small := by
  walk [improveAt, put, short_cell, short_op]

private theorem short_popAt : (popAt (n := n')).Asks ans SigBig.Small := by walk [popAt, short_cell, short_op]

end Short

section Operations

variable {pace : Pace}
omit [∀ i, SigBig (S i)]

private derive_poly claim [Feas.ask] as Feas (ans.add (answers ok))

@[poly] private theorem feas_put {a : ∀ i, Option (Fin (n i) → ℤ)} (hj : Poly Γ j) (ha : Poly Γ a) :
    Feas Γ onCells fun i => put (j i) (a i) :=
  .ask (Poly.inr (α := fun _ => Unit) (Poly.inl (β := fun _ => Unit) (Poly.inl (β := fun _ => Unit) (hj.mk ha.some))))
    .unit

private theorem feas_queue {q : Γ.ι → QueueQ ℚ} (hq : Poly Γ q)
    (small : Small Γ (fun i => (queueSig ℚ).Answer (q i)) fun i => Queue.answers (n i) (q i)) :
    Feas Γ onCells fun i => Alg.op (D := Ops (n i)) (.inl (.inr (q i))) := by poly [Feas.ask]

private theorem feas_enter (rank : PolyU Γ n) (hy : Poly Γ y) (place : Poly Γ fun i => slot (k i) (y i))
    (norm : Poly Γ fun i => quadZ (Q i) (y i)) : Feas Γ onCells fun i => enter (ok i) (okK i) (Q i) (k i) (y i) := by
  have push : Feas Γ onCells fun i =>
      Alg.op (D := Ops (n i)) (.inl (.inr (.push (slot (k i) (y i)) (quadZ (Q i) (y i))))) :=
    feas_queue (by poly) .unit
  exact claim.feas.bind (push.weaken.bind (feas_put (by poly) (by poly)))

variable (small : Small Γ _ ok)
include small

@[poly]
private theorem feas_cell (hj : Poly Γ j) : Feas Γ onCells fun i => cell (j i) :=
  have access : Feas Γ onCells fun i => Alg.op (D := Ops (n i)) (.inl (.inl (.get (j i)))) :=
    .ask (Poly.inr (α := fun _ => Unit) (Poly.inl (β := fun _ => Unit) (Poly.inl (β := fun _ => Unit)
      (hj.mk (by poly))))) small.option.option
  access.bind (.pure ((Poly.var.option_elim .none .var).congr fun p => by cases p.2.1 <;> rfl))

private theorem feas_popAt (rank : PolyU Γ n) : Feas Γ onCells fun i => popAt (n := n i) :=
  (feas_queue Queue.poly_pop
    ((Small.nat_le (n := fun i => 2 ^ n i) (by poly)).option.mono fun _ _ h j hj => (h j hj).le)).bind
    (.option_elim var (.pure .none) (feas_cell small.weaken⁺ (by poly)))

variable (hQ : GivenForm Γ Q) (hk : PolyU Γ k)
include hQ hk

private theorem feas_relaxAt (hu : Poly Γ u) (hy : Poly Γ y) :
    Feas Γ onCells fun i => relaxAt (ok i) (okK i) (Q i) (k i) (u i) (y i) := by
  have rank := hQ.rank
  have norm : Poly Γ fun i => quadZ (Q i) (y i) := poly_quadZ hQ.poly hy
  have place : Poly Γ fun i => slot (k i) (y i) := by poly
  refine (feas_cell small (by poly)).bind (.bind (.step _ (by poly)) (.ite var.snd.eq_true ?_ (.pure .unit)))
  exact feas_enter rank.weaken⁺ hy.weaken⁺ place.weaken⁺ norm.weaken⁺

private theorem feas_improveAt (hy : Poly Γ y) : Feas Γ onCells fun i => improveAt (Q i) (k i) (y i) := by
  have rank := hQ.rank
  have place : Poly Γ fun i => slot (k i) (y i) := by poly
  exact (feas_cell small place).bind (.bind (.step _ (by poly))
    (.ite var.snd.eq_true (feas_put place.weaken⁺ (by poly)) (.pure .unit)))

end Operations

private theorem paced_clear (hj : Poly Γ j) (hm : Poly Γ m) (hT : Fit Γ (fun i => T i) m) :
    Paced Γ B T M onCells fun i => clear (j i) (m i) :=
  .eachFeas hm (feas_put (by poly) .none) (fun _ _ => short_op) hT

private theorem beads_entries {A : ∀ i, Table (n i)} (hA : Beads Γ B C M A) :
    Beads Γ B C M fun i => (A i).reduceOption := hA.filterMap var

/-- A loop over a long list whose rounds are short texts. -/
private theorem paced_each {ys : ∀ i, List (Fin (n i) → ℤ)} {f : ∀ i, (Fin (n i) → ℤ) → Alg (S i ⊞ Ops (n i)) Unit}
    (hy : Beads Γ B T M ys)
    (hf : Brisk (Γ.all fun i => Fin (n i) → ℤ) (fun p => AllowedAnswers.add (ans p.1) (answers (ok p.1))) fun p =>
      f p.1 p.2.1) (short : ∀ i y, (f i y).Asks (onCells i) SigBig.Small) :
    Paced Γ B T M onCells fun i => Alg.forEach (ys i) () fun y _ => f i y :=
  .forEachSmall (fun _ _ _ => True) (fun _ _ => 0) (fun _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial) hy.lng .unit
    ((hy.small.prod (Small.unit (P := ⊤))).mono fun _ _ ⟨_, _, e, _⟩ => ⟨by simp [e], trivial⟩)
    (.feas (hf.le (Ctx.Le.refl.ext.cut var.fst fun _ => trivial)) fun _ => short _ _)
    (.of_nat_le (by simp))

variable (small : Small Γ _ ok)
include small

private theorem paced_readTable (hj : Poly Γ j) (hm : Poly Γ m) (hT : Fit Γ (fun i => T i) m) (hM : Fit Γ M m) :
    Paced Γ B T M onCells fun i => readTable (j i) (m i) :=
  .collect (D := fun _ => 0) hm (.feas (feas_cell small.weaken (by poly)) fun _ => short_cell) (hT.of_le (by simp))
    ((fitAll_list small.option hM).mono fun _ _ h => ⟨h.1, fun o ho => have ⟨_, _, out⟩ := h.2 o ho; sure_cell o out⟩)

/-- The newest long object has been read from at most `2ⁿ` cells. -/
private theorem beads_readTable (rank : PolyU Γ n) (hC : Fit Γ (fun i => C i) fun i => 2 ^ n i)
    (hM : Fit Γ M fun i => 2 ^ n i) {A : ∀ i, Table (n i)} (length : ∀ i, (A i).length ≤ 2 ^ n i)
    (entries : ∀ i, ∀ a ∈ (A i).reduceOption, ok i a) : Beads Γ (fun i => enc (A i) :: B i) C M A :=
  .var small.option hC hM rank.bd.log2_two_pow fun i =>
    ⟨length i, fun _ ho a ha => entries i a (List.reduceOption_mem_iff.2 (Option.mem_def.1 ha ▸ ho))⟩

variable {k : ∀ i, Fin (n i)} (H : GivenCell Γ B M Q V k)
include H

/-- The loop "for `y ∈ u + V`". -/
private theorem GivenCell.paced_visit (hu : Poly Γ u) : Paced Γ B (fun i => 2 ^ n i) M onCells fun i =>
    Alg.forEach ((V i).map (u i + ·)) () fun y _ => relaxAt (ok i) (okK i) (Q i) (k i) (u i) y :=
  paced_each (H.list.map (by poly)) (feas_relaxAt small.weaken H.form.weaken H.unary.weaken hu.weaken var)
    fun _ _ => short_relaxAt

private theorem GivenCell.paced_enumAt {c : Γ.ι → Hid ℕ} :
    Paced Γ B (fun i => 2 ^ n i) M onCells fun i => enumAt (ok i) (okK i) (Q i) (k i) (V i) (c i) := by
  refine .bindFeas (feas_popAt small H.form.rank) (fun _ => short_popAt) (.step_let _ var
    (.option_elim var (.pure (by poly)) (.bindFeas claim.feas (fun _ => short_op) (.bindSmall ?_ .unit ?_))))
  · exact GivenCell.paced_visit small.weaken⁺ H.weaken⁺ var.weaken
  · exact .pure ((const (.inl ⟨0⟩ : Hid ℕ ⊕ Unit)).of_enc fun _ => rfl)

/-- [MV13, Lemma 5.2] for the multiple `2` and `|V| ≤ 2 · 2ⁿ`: the time `2ⁿ (2ⁿ + 1)`. -/
private theorem GivenCell.paced_vEnumAt (ht : Poly Γ t) : Paced Γ B (fun i => 2 ^ n i * (2 ^ n i + 1)) M onCells
    fun i => vEnumAt (ok i) (okK i) (Q i) (k i) (V i) (t i) := by
  refine .given (.small ht) ht.leafCount ?_
  keep ht
  have rank := H.form.rank
  have index := H.unary
  have fewer i : 2 ^ (k i).1 ≤ 2 ^ n i := Nat.pow_le_pow_right two_pos (k i).2.le
  have read : Fit Γ (fun i => (2 ^ n i * (2 ^ n i + 1) : ℕ)) fun i => 2 ^ (k i).1 :=
    Fit.refl.of_le fun i => (fewer i).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have start : Paced Γ B _ M onCells fun i => (cvpp (Q i) (V i) (t i)).inl :=
    (paced_cvpp H.form H.list (fun i => (H.cell i).covers) ht).inl
  have closest : Small Γ _ fun i => (cvpp (Q i) (V i) (t i)).inl.Out (onCells i) :=
    small_of_sure H.form ht fun i => (cvpp_sure (H.form.pos i) (H.cell i).covers (t i)).inl
  have rounds : Paced Γ B (fun i => 2 ^ n i * (2 ^ n i + 1)) M onCells fun i =>
      .loop (enumAt (ok i) (okK i) (Q i) (k i) (V i)) ⟨0⟩ := by
    refine .loopSmall ⊤ (fun i _ => 2 ^ n i) (fun i c => (2 ^ (k i).1 - c.val + 1) * (2 ^ n i + 1)) (const _)
      (.of_le (.const 1) fun _ _ _ => le_rfl) (fun _ => trivial) (fun i c c' _ o => ?_) (fun _ _ _ => pays_last ..)
      (H.weaken.paced_enumAt small.weaken) ((Fit.refl.mul (.const 2)).of_le fun i => ?_)
    · obtain ⟨lt, rfl⟩ := out_enumAt o
      exact ⟨trivial, pays (by dsimp only; omega) _⟩
    · rw [← mul_assoc, two_mul]
      gcongr
      exacts [fewer i, Nat.one_le_two_pow]
  have output := paced_readTable (B := B) (ans := ans) small (j := fun i => 2 ^ n i) (by poly) (by poly) read
    (H.room.of_le fewer)
  refine (paced_clear (by poly) (by poly) read).seq .unit (start.bindSmall closest (.step_let _ var ?_))
  exact .seq (.feas (feas_enter rank.weaken⁺ var (by poly) (poly_quadZ H.form.poly.weaken⁺ var))
    fun _ => short_enter) .unit
    (rounds.seq .unit output).weaken⁺

/-- A layer is enumerated and entered into the array `T`. -/
private theorem GivenCell.paced_layer (hj : Poly Γ j) : Paced Γ B (fun i => 2 ^ n i * (2 ^ n i + 1)) M onCells fun i =>
    (vEnumAt (ok i) (okK i) (Q i) (k i) (V i) ((j i : ℤ) • unitVec (n i) (k i))).bind fun A =>
      (Alg.forEach A.reduceOption () fun t _ => improveAt (Q i) (k i + 1) t).bind fun _ =>
        .pure (.inl (j i + 1) : _ ⊕ List (Fin (n i) → ℤ)) := by
  have rank := H.form.rank
  have index := H.unary
  refine (H.paced_vEnumAt small (by poly)).bind (.bindSmall ?_ .unit (.pure (by poly)))
  refine paced_each (beads_entries ?_) (feas_improveAt small.weaken⁺ H.form.weaken⁺ (by poly)
    var) fun _ _ => short_improveAt
  exact beads_readTable small.weaken rank.weaken (Fit.refl.of_le fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    H.room.weaken (fun p => (sure_vEnumAt _ p.2.2).1.trans_le (Nat.pow_le_pow_right two_pos (k _).2.le))
    fun p => (sure_vEnumAt _ p.2.2).2

private theorem GivenCell.paced_layerAt {β : Γ.ι → ℚ} (hβ : Poly Γ β) (hj : Poly Γ j) :
    Paced Γ B (fun i => 2 ^ n i * (2 ^ n i + 1)) M onCells fun i =>
      layerAt (ok i) (okK i) (Q i) (h i) (k i) (β i) (V i) (j i) := by
  have distance : Poly Γ fun i => (j i : ℚ) ^ 2 * β i := by poly
  refine .given (.small distance) distance.leafCount ?_
  keep distance
  have rank := H.form.rank
  have index := H.unary
  have fewer i : 2 ^ ((k i).1 + 1) ≤ 2 ^ n i := Nat.pow_le_pow_right two_pos (k i).2
  have read : Fit Γ (fun i => (2 ^ n i * (2 ^ n i + 1) : ℕ)) fun i => 2 ^ n i :=
    Fit.refl.of_le fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  refine .step_bind hj ((paced_readTable small (const 0) (by poly) (read.of_le fewer) (H.room.of_le fewer)).bind ?_)
  have table :=
    beads_readTable (Γ := Γ.hid _ fun i => (readTable 0 (2 ^ ((k i).1 + 1))).Out (onCells i)) (B := fun p => B p.1)
    (A := fun p => p.2.1.val) small.weaken rank.weaken read.weaken H.room.weaken
    (fun p => (sure_readTable _ p.2.2).1.trans_le (fewer _)) fun p => (sure_readTable _ p.2.2).2
  refine .stepBead (table.any (by poly)) fun passes => .ite passes.eq_true ?_
    (.long (beads_entries table).lng.weaken.weakenSub.inr)
  exact .bindFeas claim.feas (fun _ => short_op) (H.paced_layer small hj).weakenHid.weaken⁺

/-- [MV13, Lemma 5.3] for polynomial `h` and `|V| ≤ 2 · 2ⁿ`: the time `4ⁿ`. -/
private theorem GivenCell.paced_vRelevantAt (hh : PolyU Γ h) :
    Paced Γ B (fun i => 4 ^ n i) M onCells fun i =>
      vRelevantAt (ok i) (okK i) (Q i) (h i) (ortho (Q i)) (k i) (V i) := by
  have last : Poly Γ fun i => (ortho (Q i)).2 (k i) := H.data.snd.app H.index
  refine .given (.small last) last.leafCount ?_
  keep last
  have index := H.unary
  have fewer i : 2 ^ ((k i).1 + 1) ≤ 2 ^ n i := Nat.pow_le_pow_right two_pos (k i).2
  have layers : Paced Γ B (fun i => 4 ^ n i) M (fun i => AllowedAnswers.add (ans i) (answers (ok i))) fun i =>
      .loop (layerAt (ok i) (okK i) (Q i) (h i) (k i) ((ortho (Q i)).2 (k i)) (V i)) 0 := by
    refine .loopSmall (fun i j => j ≤ h i + 1) (fun i _ => 2 ^ n i * (2 ^ n i + 1))
      (fun i j => (h i + 1 - j + 1) * (2 ^ n i * (2 ^ n i + 1) + 1)) (const 0) (.nat_le hh.toPoly.nat_succ)
      (fun _ => Nat.zero_le _) (fun i j j' _ o => ?_) (fun _ _ _ => pays_last ..)
      (H.weaken.paced_layerAt small.weaken last.weaken var)
      ((Fit.refl.mul ((hh.bd.add (.const 2)).mul (.const 3))).of_le fun i => ?_)
    · obtain ⟨le, rfl⟩ := out_layerAt o
      exact ⟨by omega, pays (by omega) _⟩
    · rw [Nat.sub_zero, mul_assoc]
      gcongr
      linarith [two_pow_mul_succ_le (n i), Nat.one_le_pow (n i) 4 four_pos]
  refine (paced_clear (const 0) (by poly)
    (Fit.refl.of_le fun i => (fewer i).trans (two_pow_le_four_pow _))).seq .unit (layers.bind ?_)
  exact .seq (.feas claim.feas fun _ => short_op) .unit (.long layers.var)

end Cells

/-! ## The main algorithm -/

private theorem GivenForm.small_layer (form : GivenForm Γ Q) {k : ∀ i, Fin (n i)} {j : Γ.ι → ℕ} (hk : Poly Γ k)
    (hj : Poly Γ j) : Small Γ _ fun i y => quadZ (Q i) y ≤
      (2 ^ (k i).1 + 2) ^ 2 * (quadZ (Q i) ((j i : ℤ) • unitVec (n i) (k i)) + (Q i).trace) := by
  have rank := form.rank
  exact form.small (by poly)

variable (hQ : GivenForm Γ Q) (hM : Fit Γ M fun i => 2 ^ n i)
include hQ hM

private theorem paced_voronoiCellAt {pre : ∀ i, Alg (S i) (Matrix (Fin (n i)) (Fin (n i)) ℤ)}
    {ok : ∀ i, (Fin (n i) → ℤ) → Prop} {okK : Γ.ι → ℚ → Prop} (hT : Fit Γ (fun i => T i) fun i => 4 ^ n i)
    (hh : PolyU Γ h) (first : Paced Γ B T M ans pre) (small : Small Γ _ fun i => (pre i).Out (ans i))
    (basis : ∀ i, Sure (ans i) (pre i) fun U => IsUnit U.det) (entries : Small Γ _ ok) :
    Paced Γ B T M (fun i => (ans i).add (answers (ok i))) fun i =>
      voronoiCell (Q i) (pre i).inl fun G => vRelevantAt (ok i) (okK i) G (h i) :=
  paced_voronoiCell (Good := ⊤) hT hM (fun _ _ _ _ _ _ _ => sure_vRelevantAt)
    (fun hφ H _ => (H.paced_vRelevantAt (entries.le hφ) (hh.le hφ)).monoT (hT.le hφ)) hQ first.inl
    (small.mono fun _ _ => Alg.out_inl.1) fun i => ((basis i).mono fun _ unit => ⟨unit, trivial⟩).inl

/-- VEnum may meet the vector `y` in one of the layers `j ≤ h`, if Preprocess has returned `U`. -/
private def Met {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℚ) (h : ℕ) (U : Matrix (Fin n) (Fin n) ℤ) (y : Fin n → ℤ) : Prop :=
  ∃ x : Fin n × ℕ, x.2 ≤ h ∧ quadZ (rowsGram Q U) y ≤
    (2 ^ x.1.1 + 2) ^ 2 * (quadZ (rowsGram Q U) ((x.2 : ℤ) • unitVec n x.1) + (rowsGram Q U).trace)

omit [∀ i, InterfaceCode (S i)] [∀ i, SigBig (S i)] hM in
private theorem small_met {P : ∀ i, Matrix (Fin (n i)) (Fin (n i)) ℤ → Prop} (hh : PolyU Γ h) (small : Small Γ _ P)
    (unit : ∀ i U, P i U → IsUnit U.det) : Small Γ _ fun i y => ∃ U, P i U ∧ Met (Q i) (h i) U y := by
  have places := (hQ.places.small.prod (.nat_le hh.toPoly)).le (Δ := Γ.ext _ P) Ctx.Le.refl.ext
  let Δ := (Γ.ext _ P).ext (fun p => Fin (n p.1) × ℕ) fun p x => True ∧ x.2 ≤ h p.1
  have form : GivenForm Δ fun p => rowsGram (Q p.1.1) p.1.2.1 :=
    hQ.weaken.weaken.rowsGram var.weaken fun p => unit _ _ p.1.2.2
  exact (small.bind (places.bind (form.small_layer var.fst var.snd))).mono fun _ _ ⟨U, hU, x, le, short⟩ =>
    ⟨U, hU, x, ⟨trivial, le⟩, short⟩

/-- The proof of Theorem 5.4: the time `4ⁿ` and `2^(n+2)` cells, for a function Preprocess as in Lemma 5.1. -/
theorem stored_voronoiCell_fast {pre : ∀ i, Alg (S i) (Matrix (Fin (n i)) (Fin (n i)) ℤ)}
    (hT : Fit Γ (fun i => T i) fun i => 4 ^ n i) (hh : PolyU Γ h) (first : Paced Γ B T M ans pre)
    (small : Small Γ _ fun i => (pre i).Out (ans i))
    (basis : ∀ i, Sure (ans i) (pre i) fun U => IsUnit U.det ∧ Thin (rowsGram (Q i) U) (h i)) :
    Stored Γ B T M (fun i => 2 ^ (n i + 2)) ans fun i => voronoiCell (Q i) (pre i) vRelevantFast := by
  have rank := hQ.rank
  let ok i y := ∃ U, (pre i).Out (ans i) U ∧ Met (Q i) (h i) U y
  let okK i q := ∃ x : _ × _, ((pre i).Out (ans i) x.1 ∧ ok i x.2) ∧ q = quadZ (rowsGram (Q i) x.1) x.2
  have entries : Small Γ _ ok := small_met hQ hh small fun i U o => (basis i U o).1
  have keys : Small Γ _ okK := (small.prod entries).image (by poly)
  have fits i U (o : (pre i).Out (ans i) U) k : Storable (ok i) (okK i) (rowsGram (Q i) U) (h i) k :=
    fun j le y short =>
    have met : ok i y := ⟨U, o, (k, j), le, short⟩
    ⟨met, (U, y), ⟨o, met⟩, rfl⟩
  have sim i := sim_voronoiCell (x := ((fun _ => .none, ∅), ())) (hQ.pos i)
    (fun U o => ⟨(basis i U o).1, (basis i U o).2, fits i U o⟩) rfl
  have room i : 2 * max (2 ^ (n i + 1)) (2 ^ (n i + 1)) = 2 ^ (n i + 2) := by rw [max_self, ← pow_succ']
  refine (((Realized.plainArray (by poly) entries.option).add (.queue keys rank fun _ => Poly.rat_lt)).stored
    ((hT.mul (.const 4)).of_le fun i => ?_) (fun i => (room i).le)
    (paced_voronoiCellAt hQ hM hT hh first small (fun i => (basis i).mono fun _ => And.left) entries)
    (fun _ _ => asks_voronoiCell _) (by rintro _ (_ | _) _ h <;> exact h) fun i => (sim i).safe).mimic_le
      (fun i => (sim i).mimics) fun i => (sim i).events_le
  rw [room, pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ (two_pow_le_four_pow _)

end QL.MV13
