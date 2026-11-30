/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Texts.Course

/-! # Recursive functions

`Calls Γ f ok w c a`: the object `a i` is computed in polynomial time by a program that may ask for values of `f i` at
arguments in `ok i`; the weights `w i` of these arguments add up to at most `c i`. `Poly.fix`: if `f i x` is computed
so, with calls of total weight less than `w i x`, then `f i x` is computed in time polynomial in `w i x`. -/

public section

namespace QL

open Alg

variable {Γ : Ctx}

/-- The values of `f i` at the arguments in `ok i` have polynomial size. -/
@[expose] def SmallVals (Γ : Ctx) {X : Γ.ι → Type} {Y : ∀ i, X i → Type} [∀ i x, Enc (Y i x)] (f : ∀ i x, Y i x)
    (ok : ∀ i, X i → Prop) : Prop := Small Γ (fun _ => BinaryTree) fun i v => ∃ x, ok i x ∧ v = enc (f i x)

/-- `a i` is computed in polynomial time from values of `f i` at arguments in `ok i` of total weight at most `c i`. -/
@[expose]
def Calls (Γ : Ctx) {X : Γ.ι → Type} {Y : ∀ i, X i → Type} [∀ i, Enc (X i)] [∀ i x, Enc (Y i x)] (f : ∀ i x, Y i x)
    (ok : ∀ i, X i → Prop) (w : ∀ i, X i → ℕ) {α : Γ.ι → Type} [∀ i, Enc (α i)] (c : Γ.ι → ℕ) (a : ∀ i, α i) : Prop :=
  SmallVals Γ f ok → ∃ t, Course Γ (S := fun i => .fn (X i) (Y i)) (fun i => graph (f i)) ok w t a c

section
variable (Γ) {X : Γ.ι → Type} {Y : ∀ i, X i → Type} [∀ i, Enc (X i)] [∀ i x, Enc (Y i x)] (f : ∀ i x, Y i x)
  (ok : ∀ i, X i → Prop) (w : ∀ i, X i → ℕ) {α : Γ.ι → Type} [∀ i, Enc (α i)]

/-- Given `y` with `P i y`, the object `g i y` is computed by calls of weight at most `d i y`. -/
abbrev CallsWith {β : ∀ i, α i → Type} [∀ i y, Enc (β i y)] (P : ∀ i, α i → Prop) (d : ∀ i, α i → ℕ)
    (g : ∀ i y, β i y) : Prop :=
  Calls (Γ.ext α P) (fun p => f p.1) (fun p => ok p.1) (fun p => w p.1) (fun p => d p.1 p.2.1) fun p => g p.1 p.2.1

/-- `Calls` in the situations with `R i`. -/
abbrev CallsIf (R : Γ.ι → Prop) (c : Γ.ι → ℕ) (a : ∀ i, α i) : Prop :=
  Calls (Γ.sub R) (fun p => f p.1) (fun p => ok p.1) (fun p => w p.1) (fun p => c p.1) fun p => a p.1

end

variable {X : Γ.ι → Type} {Y : ∀ i, X i → Type} [∀ i, Enc (X i)] [∀ i x, Enc (Y i x)] {f : ∀ i x, Y i x}
  {ok : ∀ i, X i → Prop} {w : ∀ i, X i → ℕ} {α β σ : Γ.ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]
  [∀ i, Enc (σ i)] {c c' : Γ.ι → ℕ} {a a' : ∀ i, α i} {R : Γ.ι → Prop}

private theorem Calls.of_ext {P : ∀ i, α i → Prop} {β : ∀ i, α i → Type} [∀ i y, Enc (β i y)] {g : ∀ i y, β i y}
    {d : ∀ i, α i → ℕ} (h : CallsWith Γ f ok w P d g) (s : SmallVals Γ f ok) :
    ∃ k : ∀ i y, Alg (.fn (X i) (Y i)) (β i y), Course (Γ.ext α P) (S := fun p => .fn (X p.1) (Y p.1))
      (fun p => graph (f p.1)) (fun p => ok p.1) (fun p => w p.1) (fun p => k p.1 p.2.1) (fun p => g p.1 p.2.1)
      fun p => d p.1 p.2.1 := by
  obtain ⟨t, ht⟩ := h s.weaken
  obtain ⟨k, rfl⟩ := Ctx.exists_curry (fun i y => Alg.pure (S := .fn (X i) (Y i)) (g i y)) t
  exact ⟨k, ht⟩

/-- Recursion. The arguments in `ok i` and the values at them are small, and `f i x` is computed from values of `f i` at
arguments in `ok i` of total weight below `w i x`. -/
theorem Poly.fix (w : ∀ i, X i → ℕ) {c : ∀ i, X i → ℕ} (small : Small Γ X ok)
    (vals : PBd (Γ.ext X ok) fun p => leafCount (f p.1 p.2.1))
    (body : CallsWith Γ f ok w ok c f) (lt : ∀ i x, ok i x → c i x < w i x) {x : ∀ i, X i} (hx : Poly Γ x)
    (ox : ∀ i, ok i (x i)) (hw : PBd Γ fun i => w i (x i)) : Poly Γ fun i => f i (x i) := by
  obtain ⟨z, hz, vals⟩ := vals.of_ext small
  obtain ⟨t, ht⟩ := Calls.of_ext body ⟨_, hz, by rintro p _ ⟨y, h, rfl⟩; exact vals _ y h⟩
  obtain ⟨_, hn, few⟩ := ht.brisk.events
  obtain ⟨n, hn, le⟩ := hn.of_ext small
  obtain ⟨m, hm, small⟩ := small
  refine of_rec (S := fun i => .fn (X i) (Y i)) (ans := fun i => Alg.graph (f i)) (fun i q => w i q * (n i + 1))
    ht.brisk.feas hm small (fun _ _ _ => rfl) (fun i q h => (ht.yields ⟨i, q, h⟩).sure)
    (fun i q h => (ht.yields ⟨i, q, h⟩).asks) (fun i q h => ?_) hx ox (hw.mul (hn.add (.const 1)))
  have events : (t i q).events (.on (Alg.graph (f i))) ≤ n i := (few ⟨i, q, h⟩).trans (Nat.cast_le.2 (le i q h))
  have weights : (t i q).total (Alg.graph (f i)) (w i) ≤ c i q := (ht.yields ⟨i, q, h⟩).total
  rw [← Laws.fn_graph]
  grw [wp_le_events_add fun _ => le_rfl, total_mul_le, events, weights]
  norm_cast
  nlinarith [lt i q h]

namespace Calls

theorem congr (h : Calls Γ f ok w c a) (e : ∀ i, a i = a' i) : Calls Γ f ok w c a' := funext e ▸ h

theorem mono (h : Calls Γ f ok w c a) (e : ∀ i, c i ≤ c' i) : Calls Γ f ok w c' a := fun s =>
  have ⟨t, ht⟩ := h s; ⟨t, ht.mono e⟩

/-- No call. -/
theorem of_poly (h : Poly Γ a) : Calls Γ f ok w c a := fun _ => ⟨_, .pure h⟩

theorem pure (h : Poly Γ a) : Calls Γ f ok w (fun _ => 0) a := of_poly h

/-- One call. -/
theorem call {x : ∀ i, X i} (hx : Poly Γ x) (ox : ∀ i, ok i (x i)) :
    Calls Γ f ok w (fun i => w i (x i)) fun i => f i (x i) := fun ⟨_, hm, s⟩ =>
  ⟨_, .ask (S := fun i => .fn (X i) (Y i)) hx ox (fun _ _ => .rfl) (hm.of_le fun i => s i _ ⟨_, ox i, rfl⟩)⟩

/-- First `a`, then `g a`. -/
theorem bind {g : ∀ i, α i → β i} {d : ∀ i, α i → ℕ} (h : Calls Γ f ok w c a)
    (hg : CallsWith Γ f ok w (fun i y => y = a i) d g) :
    Calls Γ f ok w (fun i => c i + d i (a i)) fun i => g i (a i) := by
  intro vals
  obtain ⟨t, first⟩ := h vals
  obtain ⟨k, second⟩ := of_ext hg vals
  refine ⟨_, first.bind (k := k) fun _ => ((second.congr_text fun p => ?_).congr fun p => ?_).mono fun p => ?_⟩ <;>
    rw [p.2.2]

/-- First `a`, then `g a` without calls. -/
theorem andThen {g : ∀ i, α i → β i} (h : Calls Γ f ok w c a)
    (hg : Poly (Γ.ext α fun i y => y = a i) fun p => g p.1 p.2.1) :
    Calls Γ f ok w c fun i => g i (a i) := h.bind (d := fun _ _ => 0) (pure hg)

theorem ite [∀ i, Decidable (R i)] (h : Poly Γ R) (ha : CallsIf Γ f ok w R c a)
    (ha' : CallsIf Γ f ok w (fun i => ¬R i) c' a') :
    Calls Γ f ok w (fun i => if R i then c i else c' i) fun i => if R i then a i else a' i := by
  intro vals
  obtain ⟨t, yes⟩ := ha vals.weakenSub
  obtain ⟨t', no⟩ := ha' vals.weakenSub
  exact ⟨_, .dite (f := fun i h => t ⟨i, h⟩) (g := fun i h => t' ⟨i, h⟩) h
    ((yes.congr fun p => (ite_eq_left p.2).symm).mono fun p => (ite_eq_left p.2).ge)
    ((no.congr fun p => (ite_eq_right p.2).symm).mono fun p => (ite_eq_right p.2).ge)⟩

/-- Calls inside a fold: the state is passed from one round to the next; the length has a bound of its own. -/
theorem foldl {l : ∀ i, List (β i)} {s : ∀ i, σ i} {g : ∀ i, σ i → β i → σ i} {d : ∀ i, σ i → β i → ℕ} (hl : Poly Γ l)
    (length : PBd Γ fun i => (l i).length) (hs : Poly Γ s)
    (hg : CallsWith Γ f ok w (fun i (p : σ i × β i) => ∃ u v, l i = u ++ p.2 :: v ∧ p.1 = u.foldl (g i) (s i))
      (fun i p => d i p.1 p.2) fun i p => g i p.1 p.2)
    (small : Small Γ σ fun i x => ∃ u v, l i = u ++ v ∧ x = u.foldl (g i) (s i)) :
    Calls Γ f ok w (fun i => foldCost (g i) (d i) (s i) (l i)) fun i => (l i).foldl (g i) (s i) := by
  intro vals
  obtain ⟨k, round⟩ := of_ext hg vals
  let Δ := Γ.ext (fun i => β i × σ i) fun i q => ∃ u v, l i = u ++ q.1 :: v ∧ q.2 = u.foldl (g i) (s i)
  have forget : Δ.Le Γ (·.1) := Ctx.Le.refl.ext
  have swapped := round.le (forget.cut (x := fun p => (p.2.1.2, p.2.1.1)) (.mk (.snd .var) (.fst .var)) fun p => p.2.2)
  exact ⟨_, .forEach' (f := fun i y x => k i (x, y)) hl length hs
    (small.mono fun _ _ ⟨u, ⟨v, e⟩, e'⟩ => ⟨u, v, e.symm, e'⟩) swapped⟩

end Calls

end QL
