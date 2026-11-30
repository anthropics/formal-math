/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Long.Library.Beads.Results
import QL.Run.Long.Library.Divide
import QL.Run.Long.Rules.Texts
import QL.Run.Long.Library.Lists.Tables
import all Init.Data.List.Sort.Basic
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Rules.Shared
import QL.Data.Sets.Build

/-! # Sorting and searching in long lists of short objects -/

public section

namespace QL

variable {Γ : Ctx} {V : Γ.ι → List BinaryTree} {M : Γ.ι → ℕ∞} {T : Γ.ι → ℕ} {α β γ : Γ.ι → Type}
  [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (γ i)]
  {a : ∀ i, α i} {b : ∀ i, β i} {l l' : ∀ i, List (α i)} {u : ∀ i, List (β i)}

namespace Beads

variable (h : Beads Γ V T M l)
include h

omit h in
/-- In a round of `walkBoth` that moves, the lists left are suffixes of the old ones, one member is emitted, and the
total length drops. -/
private theorem walkBoth_round {A B C : Type} {step : Option A → Option B → Option (C × Bool × Bool)} {v w c x y}
    (e : step v.head? w.head? = some (c, x, y)) (moves : x ∧ v.head? ≠ none ∨ y ∧ w.head? ≠ none) :
    (bif x then v.tail else v) <:+ v ∧ (bif y then w.tail else w) <:+ w ∧
      QL.walkBoth step v w = c :: QL.walkBoth step (bif x then v.tail else v) (bif y then w.tail else w) ∧
      (bif x then v.tail else v).length + (bif y then w.tail else w).length < v.length + w.length := by
  have goes : x ∧ v ≠ [] ∨ y ∧ w ≠ [] := by simpa using moves
  have rest {D : Type} (t : List D) z : (bif z then t.tail else t) <:+ t := by
    cases z
    exacts [List.suffix_rfl, t.tail_suffix]
  have shorter {D : Type} {t : List D} (filled : t ≠ []) : t.tail.length < t.length := by
    obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil filled
    exact Nat.lt_succ_self _
  refine ⟨rest v x, rest w y, by rw [QL.walkBoth, e]; exact ite_eq_left goes, ?_⟩
  obtain ⟨rfl, filled⟩ | ⟨rfl, filled⟩ := goes
  exacts [Nat.add_lt_add_of_lt_of_le (shorter filled) (rest w y).length_le,
    Nat.add_lt_add_of_le_of_lt (rest v x).length_le (shorter filled)]

/-- Two lists are read side by side. -/
theorem walkBoth {step : ∀ i, Option (α i) → Option (β i) → Option (γ i × Bool × Bool)} (h' : Beads Γ V T M u)
    (moves : ∀ i a b c x y, step i a b = some (c, x, y) → x ∧ a ≠ none ∨ y ∧ b ≠ none)
    (hs : Poly (Γ.ext (fun i => Option (α i) × Option (β i)) fun i z => (∀ a ∈ z.1, a ∈ l i) ∧ ∀ b ∈ z.2, b ∈ u i)
      fun p => step p.1 p.2.1.1 p.2.1.2) : Beads Γ V T M fun i => walkBoth (step i) (l i) (u i) := by
  have heads := h.small.option.prod h'.small.option
  obtain ⟨K, hK, le⟩ := heads.image (f := fun i z => step i z.1 z.2) hs
  have emitted : Small Γ γ fun i c => c ∈ QL.walkBoth (step i) (l i) (u i) := .of_le hK fun i c hc => by
    obtain ⟨a, b, _, _, ha, hb, e⟩ := mem_walkBoth hc
    exact le_trans (Nat.le_add_left_of_le (Nat.le_add_right ..)) (le i _ ⟨(a, b), ⟨ha, hb⟩, e.symm⟩)
  have fits {A} (few : Fit Γ A fun i => (l i).length + (u i).length) :
      Fit Γ A fun i => leafCount (QL.walkBoth (step i) (l i) (u i)) :=
    .list emitted few fun _ => ⟨length_walkBoth_le .., fun _ => id⟩
  have time := h.lng.fit_length.add h'.lng.fit_length
  have room := fits (h.lng.fitM_length.add h'.lng.fitM_length)
  let Inv i (p : List (α i) × List (β i) × Unit × List (γ i)) : Prop :=
    p.1 <:+ l i ∧ p.2.1 <:+ u i ∧ p.2.2.2 ++ QL.walkBoth (step i) p.1 p.2.1 = QL.walkBoth (step i) (l i) (u i)
  let round i (z : Option (γ i × Bool × Bool)) : (Unit × List (γ i) × Alg.Orders) ⊕ Unit :=
    z.elim (.inr ()) fun z => .inl ((), [z.1], false, z.2)
  refine ⟨.refit (.fst (.scan (r := fun i => (QL.walkBoth (step i) (l i) (u i), ()))
    (g := fun i => (l i, u i, (), [])) (fun _ p => p) (fun i p => round i (step i p.1.head? p.2.1.head?))
    (fun _ => Alg.passOn) Inv (fun _ _ => 0) (fun _ p => p.1.length + p.2.1.length) h.lng h'.lng (.const ())
    (fun _ => ⟨⟨List.suffix_rfl, List.suffix_rfl, rfl⟩, rfl⟩) ?more ?stop ?body time
    (.of_fit room fun i _ ⟨p, hp, e⟩ => e ▸ hp.2.2 ▸ leafCount_le_of_sublist (List.sublist_append_left ..))))
    (fits time) room, emitted, (h.lg.log2_add h'.lg).log2_mono fun _ => length_walkBoth_le ..⟩
  case more =>
    rintro i ⟨v, w, _, o⟩ _ ⟨hv, hw, rest⟩ e
    rcases e' : step i v.head? w.head? with _ | ⟨c, x, y⟩ <;> rw [e'] at e <;> cases e
    obtain ⟨left, right, emits, shorter⟩ := walkBoth_round e' (moves i _ _ c x y e')
    rw [emits, List.append_cons] at rest
    exact ⟨⟨left.trans hv, right.trans hw, rest⟩, shorter, rfl⟩
  case stop =>
    rintro i ⟨v, w, _, o⟩ _ ⟨-, -, rest⟩ e
    rcases e' : step i v.head? w.head? with _ | z <;> rw [e'] at e <;> cases e
    rw [QL.walkBoth, e'] at rest
    exact ⟨by simpa using rest, Nat.zero_le _⟩
  case body =>
    have given := Big.unhide₂ (V := V) (M := M) (S := fun _ => noInterface) (ans := fun _ => ⊤)
      (f := fun i a b => .charge 0 (round i (step i a b))) heads (Lng.small (by poly [round]))
    have seen := Ctx.Le.refl.ext.hide (Δ := Γ.hid _ Inv) (P := fun i (z : Option (α i) × Option (β i)) =>
      (∀ a ∈ z.1, a ∈ l i) ∧ ∀ b ∈ z.2, b ∈ u i) (fun p => (p.2.1.val.1.head?, p.2.1.val.2.1.head?)) fun p =>
      ⟨fun _ ha => p.2.2.1.mem (List.mem_of_mem_head? ha), fun _ hb => p.2.2.2.1.mem (List.mem_of_mem_head? hb)⟩
    exact (given.le seen).vars [0, 1] 3

theorem mergeSort {le : ∀ i, α i → α i → Bool}
    (hle : Poly (Γ.ext (fun i => α i × α i) fun i p => p.1 ∈ l i ∧ p.2 ∈ l i) fun p => le p.1 p.2.1.1 p.2.1.2) :
    Beads Γ V T M fun i => (l i).mergeSort (le i) := by
  let Δ := Γ.hid _ fun i q => q <:+: l i ∧ ¬q.length ≤ 1
  have part {W : Δ.ι → List BinaryTree} (g : ∀ {δ : Type}, List δ → List δ)
      (sub : ∀ {δ} (q : List δ), (g q).Sublist q) :
      Beads Δ (fun p => enc ((g p.2.1.val).mergeSort (le _)) :: W p) (fun p => leafCount p.2.1.val) (fun p => M p.1)
        (fun p => (g p.2.1.val).mergeSort (le _)) ∧ ∀ p : Δ.ι, (g p.2.1.val).mergeSort (le _) ⊆ l p.1 :=
    have mem (p : Δ.ι) x hx : x ∈ l p.1 := p.2.2.1.mem ((sub _).mem (List.mem_mergeSort.1 hx))
    have short (p : Δ.ι) := (List.length_mergeSort _).trans_le (sub p.2.1.val).length_le
    ⟨.var h.small.weaken (Fit.refl.of_le fun _ => (length_lt_leafCount _).le)
      (h.lng.fitM_length.weaken.of_le fun p => p.2.2.1.length_le) (h.lg.weaken.log2_mono fun p => p.2.2.1.length_le)
      fun p => ⟨short p, mem p⟩, mem⟩
  have first := part (W := fun _ => []) List.firstHalf fun _ => List.take_sublist ..
  have second := part (W := fun p => [enc (p.2.1.val.firstHalf.mergeSort (le _))]) List.secondHalf
    fun _ => List.drop_sublist ..
  have merged := first.1.tail.walkBoth second.1 (step := fun p => mergeStep (le p.1)) ?moves ?step
  · refine h.of_subset (.refit_le ?_ h.lng fun _ => (leafCount_perm (List.mergeSort_perm ..)).le)
      (fun _ _ => List.mem_mergeSort.1) fun _ => (List.length_mergeSort _).le
    refine h.lng.halve (f := fun i q => q.mergeSort (le i)) (fun _ => leafCount) h.lg (fun _ _ => le_rfl)
      (fun _ u v => (leafCount_append u v).ge) h.lng.size
      ((Lng.var .refl (h.lng.sizeM.weaken.of_le fun p => leafCount_le_of_sublist p.2.2.1.sublist)).congr ?_)
      (merged.lng.congr ?_)
    · rintro ⟨i, ⟨_ | ⟨a, _ | _⟩⟩, -, h⟩ <;> simp at h ⊢
    · rintro ⟨i, ⟨_ | ⟨a, _ | ⟨b, q⟩⟩⟩, -, h⟩ <;> simp at h
      simp [walkBoth_mergeStep, List.mergeSort, List.firstHalf, List.secondHalf]
  case moves => rintro i (_ | a) (_ | b) c x y e <;> simp [mergeStep] at e ⊢ <;> grind
  case step =>
    refine .option_elim Poly.var.fst (by poly) (.some (.option_elim (by poly) (by poly) (.ite' ?_ (by poly) (by poly))))
    exact (hle.feed₂ (f := le) Ctx.Le.refl.ext.ext.ext.ext (.weaken .var) .var fun p =>
      ⟨first.2 _ (p.1.1.2.2.1 _ p.1.2.2), second.2 _ (p.1.1.2.2.2 _ p.2.2)⟩).eq_true

omit h in
/-- The values of the table `tb` at the keys `l`. -/
theorem lookups [∀ i, Enc.Injective (α i)] [∀ i, DecidableEq (α i)] {tb : ∀ i, List (α i × β i)} (h : Beads Γ V T M tb)
    (hq : Beads Γ V T M l) : Beads Γ V T M fun i => (l i).map fun k => (tb i).lookup k := by
  let _ : ∀ i, LinearOrder (α i) := fun i => encOrder (α i)
  have le {Δ : Ctx} {φ : Δ.ι → Γ.ι} {x y : ∀ j, α (φ j)} (hx : Poly Δ x) (hy : Poly Δ y) : Poly Δ fun j => x j ≤ y j :=
    hx.encLe hy
  have queries := hq.zipIdx.mergeSort (le := fun _ a b => a.1 ≤ b.1) (le Poly.var.fst.fst Poly.var.snd.fst).decide
  have table := h.mergeSort (le := fun _ a b => a.1 ≤ b.1) (le Poly.var.fst.fst Poly.var.snd.fst).decide
  have answers := (queries.walkBoth table (step := fun _ => lookupStep) ?_ (by poly [lookupStep, le])).filterMap
    (f := fun _ => id) .var
  · exact ((answers.mergeSort (le := fun _ a b => a.1 ≤ b.1) (by poly)).map Poly.var.snd).congr fun _ => lookups_eq ..
  · rintro i (_ | a) (_ | b) c x y e <;> simp [lookupStep] at e <;> grind

/-- The members at the positions `qs`. -/
theorem getDs {qs : Γ.ι → List ℕ} (hq : Beads Γ V T M qs) (ha : Poly Γ a) :
    Beads Γ V T M fun i => (qs i).map fun j => (l i).getD j (a i) := by
  refine h.once fun h => ?_
  have positions : Beads Γ (fun i => enc (l i) :: V i) T M fun i => List.range (l i).length :=
    h.length.givenBeads fun hn => .range hn h.lng.fit_length.weaken h.lng.fitM_length.weaken
  refine (((positions.zip h).lookups hq.tail).map (f := fun i o => o.getD (a i)) (by poly)).congr fun i => ?_
  simp [List.lookup_positions]

omit h

variable {tb : ∀ i, List (α i × β i)}
  [∀ i, Enc.Injective (α i)] [∀ i, DecidableEq (α i)] [beq : ∀ i, BEq (α i)] [∀ i, LawfulBEq (α i)]

/-- The values at the keys `l`, with a default. -/
theorem lookupD (h : Beads Γ V T M tb) (hq : Beads Γ V T M l) (hb : Poly Γ b) :
    Beads Γ V T M fun i => (l i).map fun k => ((tb i).lookup k).getD (b i) := by
  obtain rfl : beq = fun _ => instBEqOfDecidableEq := funext fun _ => lawful_beq_subsingleton ..
  exact ((h.lookups hq).map (f := fun i o => o.getD (b i)) (Poly.var.option_getD hb.weaken)).congr fun _ => List.map_map

/-- Whether each member of `l` occurs in `l'`. -/
theorem occurs (hq : Beads Γ V T M l) (h : Beads Γ V T M l') :
    Beads Γ V T M fun i => (l i).map fun k => decide (k ∈ l' i) :=
  ((h.map (f := fun _ x => (x, true)) (.mk .var (.const _))).lookupD hq (.const false)).congr fun i =>
    List.map_congr_left fun k _ => by induction l' i <;> grind

end Beads

end QL
