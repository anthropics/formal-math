/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Events.Paths

/-! # The events of a computation

`Exhibits fair top P X`: the live paths in `P`, seen among all runs that begin with one of them, are as `X` says. -/

public section

namespace QL.Machine

open Crypto Crypto.Comp ITree Prog

variable {Ω α β : Type} {ar : Arity Ω Empty}
  {top w : ℕ} {p p' : Trace (Rec ar)}

/-! ## Live paths -/

/-- The path has the weight zero from every state of `top` qubits. -/
@[expose] def Null (top : ℕ) (p : Trace (Rec ar)) : Prop := ∀ σ : QState top, (bankAfter ⟨top, σ⟩ p).qs = 0

theorem Null.append (h : Null top p) (p') : Null top (p ++ p') := fun σ => by
  have zero (K : QBank) (zero : K.qs = 0) : (bankAfter K p').qs = 0 := by
    induction p' generalizing K with
    | nil => exact zero
    | cons e p' ih => exact ih _ (bankStep_eq_zero zero e)
  rw [bankAfter, List.foldl_append]
  exact zero _ (h σ)

theorem Null.prepend (h : Null (widthAfter top p) p') : Null top (p ++ p') := fun σ => by
  rw [bankAfter, List.foldl_append]
  have width : (bankAfter ⟨top, σ⟩ p).W = widthAfter top p := width_bankAfter ..
  exact (width ▸ h :) (bankAfter ⟨top, σ⟩ p).qs

variable (fair : Exchange ar.inLen ar.outLen → Prop)

/-- The path may occur, and its exchanges are fair. -/
structure Live (top : ℕ) (p : Trace (Rec ar)) : Prop where
  possible : ¬Null top p
  fair : ∀ e, .call e ∈ eventsOf top p → fair e

/-- The live paths in `P`, seen among runs `T` all of which begin with such a path, are as `X` says. -/
@[expose] def Exhibits (top : ℕ) (P : Trace (Rec ar) → β → Prop) (X : List (Sight ar) → β → Prop) : Prop :=
  ∀ T : Set (List (QL.Event ar)), (∀ r ∈ T, ∃ p b, P p b ∧ Live fair top p ∧ eventsOf top p <+: r) →
    ∀ p b, P p b → Live fair top p → X (annotate T (eventsOf top p)) b

/-- Wherever its `w` qubits lie, `t` shows `X`. -/
@[expose] def Traced (w : ℕ) (t : Comp (Rec ar) β) (X : List (Sight ar) → β → Prop) : Prop :=
  ∀ top ρ, IsPlacement w top ρ → Exhibits fair top (rename ρ t).Path X

variable {fair}

theorem Live.left (h : Live fair top (p ++ p')) : Live fair top p :=
  ⟨fun null => h.possible (null.append _), fun e he => h.fair e (eventsOf_append .. ▸ List.mem_append_left _ he)⟩

theorem Live.right (h : Live fair top (p ++ p')) : Live fair (widthAfter top p) p' :=
  ⟨fun null => h.possible null.prepend, fun e he => h.fair e (eventsOf_append .. ▸ List.mem_append_right _ he)⟩

theorem annotate_append (T : Set (List (QL.Event ar))) (l l' : List (QL.Event ar)) :
    annotate T (l ++ l') = annotate T l ++ annotate {r | l ++ r ∈ T} l' := by
  refine List.ext_getElem (by simp [annotate]) fun i _ _ => ?_
  by_cases hi : i < l.length
  · simp [annotate, hi, List.take_append_of_le_length hi.le]
  · simp [annotate, List.getElem_append, hi, List.take_append, List.take_of_length_le (not_lt.1 hi)]

@[simp] theorem map_fst_annotate (T : Set (List (QL.Event ar))) (l) : (annotate T l).map (·.1) = l :=
  List.ext_getElem (by simp [annotate]) (by simp [annotate])

theorem idle_append {l l' : List (Sight ar)} : Idle (l ++ l') ↔ Idle l ∧ Idle l' := List.forall_mem_append

theorem idle_nil : Idle ([] : List (Sight ar)) := nofun

namespace Exhibits

variable {P P' : Trace (Rec ar) → β → Prop} {X X' : List (Sight ar) → β → Prop}

theorem anti (h : Exhibits fair top P X) (le : ∀ p b, P' p b → P p b) : Exhibits fair top P' X :=
  fun T hT p b path => h T (fun r hr => have ⟨p, b, path, rest⟩ := hT r hr; ⟨p, b, le _ _ path, rest⟩) p b (le _ _ path)

theorem mono (h : Exhibits fair top P X) (le : ∀ l b, X l b → X' l b) : Exhibits fair top P X' :=
  fun T hT p b path live => le _ _ (h T hT p b path live)

/-- The result is seen through `f`. -/
theorem map {f : β → α} {X : List (Sight ar) → α → Prop} (h : Exhibits fair top P fun l b => X l (f b)) :
    Exhibits fair top (fun p a => ∃ b, P p b ∧ a = f b) X := by
  rintro T hT p _ ⟨b, path, rfl⟩
  exact h T (fun r hr => have ⟨p, _, ⟨b, path, _⟩, rest⟩ := hT r hr; ⟨p, b, path, rest⟩) p b path

/-- Among the runs that begin with a path of `t` and go on in `Q`, those that begin with `p` go on in `Q a`. -/
theorem residual {t : Comp (Rec ar) α} {Q : α → Trace (Rec ar) → β → Prop} {T : Set (List (QL.Event ar))} {a}
    (hT : ∀ r ∈ T, ∃ p b, (∃ p₁ a p₂, t.Path p₁ a ∧ Q a p₂ b ∧ p = p₁ ++ p₂) ∧ Live fair top p ∧ eventsOf top p <+: r)
    (path : t.Path p a) (r) (hr : eventsOf top p ++ r ∈ T) :
    ∃ p' b, Q a p' b ∧ Live fair (widthAfter top p) p' ∧ eventsOf (widthAfter top p) p' <+: r := by
  obtain ⟨_, b, ⟨p₁, a', p₂, first, second, rfl⟩, live, begins⟩ := hT _ hr
  rw [eventsOf_append] at begins
  obtain ⟨rfl, rfl⟩ := eq_of_events_prefix path first (List.prefix_append ..) ((List.prefix_append ..).trans begins)
  exact ⟨p₂, b, second, live.right, (List.prefix_append_right_inj _).1 begins⟩

/-- A computation, then paths that depend on its result. -/
theorem bind {t : Comp (Rec ar) α} {Q : α → Trace (Rec ar) → β → Prop} {Y : List (Sight ar) → α → Prop}
    {Z : α → List (Sight ar) → β → Prop} (h : Exhibits fair top t.Path Y)
    (h' : ∀ p a, t.Path p a → Live fair top p → Exhibits fair (widthAfter top p) (Q a) (Z a)) :
    Exhibits fair top (fun p b => ∃ p₁ a p₂, t.Path p₁ a ∧ Q a p₂ b ∧ p = p₁ ++ p₂)
      fun l b => ∃ l₁ a l₂, Y l₁ a ∧ Z a l₂ b ∧ l = l₁ ++ l₂ := by
  rintro T hT _ b ⟨p₁, a, p₂, first, second, rfl⟩ live
  rw [eventsOf_append, annotate_append]
  refine ⟨_, a, _, h T (fun r hr => ?_) p₁ a first live.left,
    h' p₁ a first live.left _ (residual hT first) p₂ b second live.right, rfl⟩
  obtain ⟨_, _, ⟨q₁, a', q₂, first, -, rfl⟩, live, begins⟩ := hT r hr
  exact ⟨q₁, a', first, live.left, (List.prefix_append ..).trans (eventsOf_append .. ▸ begins)⟩

end Exhibits

/-! ## Rules for computations -/

namespace Traced

variable {t : Comp (Rec ar) α} {X X' : List (Sight ar) → α → Prop} {Y : List (Sight ar) → β → Prop}

theorem mono (h : Traced fair w t X) (le : ∀ l a, X l a → X' l a) : Traced fair w t X' :=
  fun top ρ hρ => (h top ρ hρ).mono le

theorem all {ι : Sort*} {X : ι → List (Sight ar) → α → Prop} (h : ∀ i, Traced fair w t (X i)) :
    Traced fair w t fun l a => ∀ i, X i l a := fun top ρ hρ T hT p a path live i => h i top ρ hρ T hT p a path live

theorem done {a : α} (h : X [] a) : Traced fair w (.done a) X := by
  rintro top ρ - T - p b path -
  cases path
  exact h

theorem map {f : α → β} (h : Traced fair w t fun l a => Y l (f a)) : Traced fair w (t.map f) Y := fun top ρ hρ =>
  (h top ρ hρ).map.anti fun _ _ path => path_map.1 (rename_map ρ t f ▸ path)

theorem bind {k : α → Comp (Rec ar) β} {Z : α → List (Sight ar) → β → Prop} (scope : t.Scoped w) (h : Traced fair w t X)
    (h' : ∀ p a, t.Path p a → Traced fair w (k a) (Z a)) :
    Traced fair w (t.bind k) fun l b => ∃ l₁ a l₂, X l₁ a ∧ Z a l₂ b ∧ l = l₁ ++ l₂ := fun top ρ hρ => by
  refine ((h top ρ hρ).bind (Q := fun a => (rename ρ (k a)).Path) fun p a path _ => ?_).anti
    fun _ _ path => path_bind.1 (rename_bind ρ t k ▸ path)
  obtain ⟨_, path', -⟩ := path_rename.1 path
  exact (widthAfter_of_scoped (scope.rename hρ) path).symm ▸ h' _ a path' top ρ hρ

/-- The same, what follows being known for the results that are shown. -/
theorem bind_of_shown {k : α → Comp (Rec ar) β} (scope : t.Scoped w) (h : Traced fair w t X)
    (h' : ∀ a, Traced fair w (k a) fun l₂ b => ∀ l₁, X l₁ a → Y (l₁ ++ l₂) b) : Traced fair w (t.bind k) Y :=
  (bind scope h fun _ a _ => h' a).mono fun _ _ ⟨_, _, _, first, second, e⟩ => e ▸ second _ first

/-- A call, of an oracle or of the recorder. -/
theorem call {o} {q : BitVec ((recording ar).inLen o)} {k : BitVec ((recording ar).outLen o) → Comp (Rec ar) β}
    (h : ∀ a, (∀ e, Event.ofExchange ⟨o, q, a⟩ = .call e → fair e) → Traced fair w (k a) fun l b =>
      ∀ s : Sight ar, s.1 = .ofExchange ⟨o, q, a⟩ → Y (s :: l) b) : Traced fair w (.ask (.call o) q k) Y := by
  intro top ρ hρ T hT p b path live
  cases path with | @ask _ _ _ a p _ path =>
  have one (a) : (perform (Θ := Rec ar) (.call o) q).Path [⟨.call o, q, a⟩] a := .ask a (.done a)
  refine (annotate_append T [_] _).symm ▸ h a (fun e he => live.fair e (he ▸ List.mem_cons_self)) top ρ hρ _
    (Exhibits.residual (T := T) (Q := fun a => (rename ρ (k a)).Path) (fun r hr => ?_) (one a)) p b path
    (live.right (p := [_])) _ rfl
  obtain ⟨_, b, path, more⟩ := hT r hr
  cases path with | ask a path => exact ⟨_, b, ⟨_, a, _, one a, path, rfl⟩, more⟩

end Traced

end QL.Machine
