/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Law.Lawful
public import QL.Text.Alg.Loops.Lists
public import QL.Text.Alg.Value.Det

/-! # Texts that return one value, whatever the oracles are -/

public section

open scoped ENNReal

namespace QL.Alg

variable {S : Interface} {α β : Type} {ans : AllowedAnswers S} {L : Laws S} {t : Alg S α} {k : α → Alg S β} {a : α}
  {b : β} {l : List α}

/-- The text `t` returns `a` without an answer. So it returns `a` and makes no call, whatever the oracles are. -/
structure Always (t : Alg S α) (a : α) : Prop where
  unanswered : t.Out ⊥ a

/-- A text without oracles. -/
theorem Out.always [IsEmpty S.Query] (h : t.Out ans a) : Always t a := ⟨h.mono isEmptyElim⟩

/-- A text without calls returns its only possible output, if it ends. -/
theorem Abides.always (h : t.Abides ans ⊥ (· = a)) (ends : t.events (.on ans) ≠ ⊤) : Always t a :=
  have ⟨b, out⟩ := exists_out_on one_ne_zero (fun q asked => (h.asks q asked).elim) ends
  ⟨h.sure b out ▸ (mono_of_asked_both fun q asked => (h.asks q asked).elim).1 b out⟩

namespace Always

theorem pure : Always (.pure a : Alg S α) a := ⟨rfl⟩

theorem step [Enc α] {line} : Always (.step line a : Alg S α) a := ⟨out_step.2 rfl⟩

theorem bind (h : Always t a) (h' : Always (k a) b) : Always (t.bind k) b := ⟨a, h.unanswered, h'.unanswered⟩

theorem step_bind [Enc α] {line} (h : Always (k a) b) : Always ((Alg.step line a).bind k) b := step.bind h

theorem map {g : α → β} (h : Always t a) (e : g a = b) : Always (t.bind fun x => .pure (g x)) b := h.bind (e ▸ pure)

theorem congr {a'} (h : Always t a) (e : a = a') : Always t a' := e ▸ h

theorem forEach {f : α → β → Alg S β} {g : β → α → β} (h : ∀ x s, Always (f x s) (g s x)) :
    Always (forEach l b f) (l.foldl g b) := ⟨.forEach fun x _ s => (h x s).unanswered⟩

theorem mapA {f : α → Alg S β} {g : α → β} (h : ∀ x, Always (f x) (g x)) : Always (mapA l f) (l.map g) :=
  ⟨.mapA fun x _ => (h x).unanswered⟩

theorem subst {S' : Interface} {g : ∀ q, Alg S' (S.Answer q)} (h : Always t a) : Always (t.subst g) a :=
  ⟨out_subst.2 (h.unanswered.mono nofun)⟩

variable (h : Always t a)
include h

theorem abides {ok} : t.Abides ans ok (· = a) := (h.unanswered.abides nofun).weaken nofun

theorem sure (ans) : t.Sure ans (· = a) := (h.abides (ok := ⊤)).sure

theorem asks (ans ok) : t.Asks ans ok := h.abides.asks

theorem out (ans b) : t.Out ans b ↔ b = a := ⟨h.sure ans b, fun e => e ▸ h.unanswered.mono nofun⟩

theorem value_eq [Nonempty α] (O) : t.value O = a := ((h.out ..).2 rfl).value_eq

theorem sure_bind {P} (h' : (k a).Sure ans P) : (t.bind k).Sure ans P := (h.sure ans).bind fun _ e => e ▸ h'

theorem asks_bind {ok} (h' : (k a).Asks ans ok) : (t.bind k).Asks ans ok :=
  (h.asks ans ok).bind fun _ out => h.sure ans _ out ▸ h'

theorem abides_bind {ok P} (h' : (k a).Abides ans ok P) : (t.bind k).Abides ans ok P :=
  h.abides.bind fun _ e => e ▸ h'

/-- If rounds are not counted, the text may be replaced by its output. -/
theorem wp_free {V : Type} [CompleteLattice V] [HAdd ℝ≥0∞ V V] [Payoff V] {E : Fn S V} (hE : E.Good ans) (f) :
    t.wp E 0 f = f a := by
  obtain ⟨h⟩ := h
  induction t with
  | pure | note => exact congrArg f h.symm
  | ask q => exact h.elim
  | bind t k ih ih' =>
    obtain ⟨c, first, second⟩ := h
    exact (ih _ first).trans (ih' c f second)
  | loop b s ih =>
    have round s : _ = (b s).wp E 0 _ := (wp_loop_eq hE b f s).trans (Payoff.zero_add _)
    exact h.loop_rec (fun s last => (round s).trans (ih s _ last)) fun s _ first _ rest =>
      (round s).trans ((ih s _ first).trans rest)

/-- If rounds are not counted, the text costs nothing. -/
theorem spends {B : Type} [CommSemiring B] {ok} {p : S.Query → B} {r} :
    t.Spends ans ok L p 0 r (· = a) := .of_silent h.abides

/-- Calls have a price, but none is made. -/
theorem wp_laws {p f} : t.wp (L.fn p) 0 f = f a := h.wp_free (L.good p) f

theorem dist (L) : t.Dist L (.pure a) := fun f => h.wp_laws.trans (Law.pure (E := L.fn 0) a f)

/-- What follows has the law that it has for `a`. -/
theorem dist_bind {μ} (h' : (k a).Dist L μ) : (t.bind k).Dist L μ := fun f => h.wp_laws.trans (h' f)

theorem prob_bind (k : α → Alg S β) (P : β → Prop) : (t.bind k).prob L P = (k a).prob L P := h.wp_laws

theorem lawful_bind (h' : Lawful L (k a)) : Lawful L (t.bind k) := h'.imp fun _ => h.dist_bind

end Always

end QL.Alg
