/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Wp

/-! # Texts that make a call or a round of a loop before they end -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S S' : Interface} {α : Type}

/-- A call or a round of a loop comes, or else the output satisfies `P`. -/
@[expose] def EventOr : {α : Type} → Alg S α → (α → Prop) → Prop
  | _, .pure a, P => P a
  | _, .note _, P => P ()
  | _, .ask _, _ | _, .loop .., _ => True
  | _, .bind t k, P => t.EventOr fun a => (k a).EventOr P

/-- A call or a round of a loop comes before the algorithm ends. -/
@[expose] def Event (t : Alg S α) : Prop := t.EventOr fun _ => False

theorem EventOr.mono {t : Alg S α} {P P' : α → Prop} (ht : t.EventOr P) (e : ∀ a, P a → P' a) :
    t.EventOr P' := by
  induction t with
  | pure | note => exact e _ ht
  | ask | loop => trivial
  | bind _ _ ih ih' => exact ih ht fun a h => ih' a h e

private theorem EventOr.subst {t : Alg S α} {h : ∀ q, Alg S' (S.Answer q)} {P} (ht : t.EventOr P)
    (hh : ∀ q, (h q).Event) :
    (t.subst h).EventOr P := by
  induction t with
  | pure | note => exact ht
  | ask q => exact EventOr.mono (hh q) nofun
  | bind _ _ ih ih' => exact (ih ht).mono fun a h => ih' a h
  | loop => trivial

theorem Event.subst {t : Alg S α} {h : ∀ q, Alg S' (S.Answer q)} (ht : t.Event) (hh : ∀ q, (h q).Event) :
    (t.subst h).Event := EventOr.subst ht hh

theorem Event.inl {t : Alg S α} (h : t.Event) : (t.inl : Alg (S ⊞ S') α).Event := h.subst fun _ => trivial

theorem Event.either {S₁ S₂ : Interface} {t₁ : ∀ q, Alg S' (S₁.Answer q)} {t₂ : ∀ q, Alg S' (S₂.Answer q)}
    (h₁ : ∀ q, (t₁ q).Event) (h₂ : ∀ q, (t₂ q).Event) : ∀ q, (either t₁ t₂ q).Event
  | .inl q => h₁ q
  | .inr q => h₂ q

variable {V : Type} [CompleteLattice V] [HAdd ℝ≥0∞ V V] [Payoff V] {_ : Marking V} {ans : AllowedAnswers S} {E : Fn S V}
  {x y : ℝ≥0∞} {t : Alg S α} {f : α → V}

private theorem EventOr.le_wp {P} (h : t.EventOr P) (e : ∀ a, P a → x + (⊥ : V) ≤ f a) :
    x + (⊥ : V) ≤ t.wp (E.price x) x f := by
  induction t with
  | pure => exact e _ h
  | note v => exact (Payoff.add_le_add_right bot_le x).trans ((Marking.add_le v ⊥ x).trans (Marking.mono v (e _ h)))
  | ask q => exact Payoff.add_le_add_right bot_le x
  | bind t k ih ih' => exact ih h fun a h' => ih' a h' e
  | loop b s => exact le_iInf₂ fun X hX => (Payoff.add_le_add_right bot_le x).trans (hX s)

theorem Event.le_wp (h : t.Event) : x + (⊥ : V) ≤ t.wp (E.price x) x f := EventOr.le_wp h nofun

private theorem EventOr.add_wp_le {P} {g : α → V} (h : t.EventOr P) (hE : E.Good ans) (le : ∀ a, f a ≤ g a)
    (e : ∀ a, P a → x + f a ≤ g a) : x + t.wp (E.price y) y f ≤ t.wp (E.price (x + y)) (x + y) g := by
  have more {β} {u : Alg S β} {f g : β → V} (le : ∀ a, f a ≤ g a) :
      u.wp (E.price y) y f ≤ u.wp (E.price (x + y)) (x + y) g :=
    (wp_price_mono hE le_add_self).trans (wp_mono (hE.price _) fun a _ => le a)
  induction t with
  | pure => exact e _ h
  | note v => exact (Marking.add_le v _ x).trans (Marking.mono v (e _ h))
  | ask q => exact (Payoff.add_assoc ..).ge.trans (wp_mono (t := .ask q) (hE.price _) fun a _ => le a)
  | bind t k ih ih' => exact ih h (fun _ => more le) fun a h' => ih' a h' le e
  | loop b s =>
    rw [wp_loop_eq (hE.price _), wp_loop_eq (hE.price _) b, Payoff.add_assoc]
    gcongr
    refine more ?_
    rintro (s | a)
    exacts [more le, le a]

/-- The first event pays for what precedes it. -/
theorem Event.add_wp_le (h : t.Event) (hE : E.Good ans) :
    x + t.wp (E.price y) y f ≤ t.wp (E.price (x + y)) (x + y) f := EventOr.add_wp_le h hE (fun _ => le_rfl) nofun

attribute [pointwise] Event.le_wp Event.add_wp_le

end QL.Alg
