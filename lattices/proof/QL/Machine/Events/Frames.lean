/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Events.Traces
import Crypto.Words.Memory
import QL.Machine.Events.Occurs

/-! # Idle events between the calls of a text

`B.loose` allows idle events at the end; those before an event of the text are absorbed by it. -/

public section

namespace QL

open Crypto Machine

variable {Ω α β σ : Type} {ar : Arity Ω Empty} {S : Interface} {l l' first : List (Sight ar)}

/-- The procedure may be stopped, and then returns «failure». -/
@[expose] def Behavior.stopped {E : Type} (B : Behavior E α) : Behavior E (Option α) := fun es o => B es o.join

namespace Behavior

variable {B : Behavior (Sight ar) α} {o : Option α}

/-- Idle events may follow. -/
@[expose] def loose (B : Behavior (Sight ar) α) : Behavior (Sight ar) α :=
  fun l o => ∃ l' last, l = l' ++ last ∧ Idle last ∧ B l' o

/-- Idle events may precede the first event. -/
@[expose] def Absorbs (B : Behavior (Sight ar) α) : Prop := ∀ first l o, Idle first → B l o → l = [] ∨ B (first ++ l) o

theorem to_loose (h : B l o) : B.loose l o := ⟨l, [], by simp, idle_nil, h⟩

theorem loose.mono (h : B.loose l o) {B' : Behavior (Sight ar) β} {o'} (le : ∀ l, B l o → B' l o') : B'.loose l o' :=
  have ⟨l, last, e, idle, h⟩ := h; ⟨l, last, e, idle, le l h⟩

theorem loose.append (h : B.loose l o) (idle : Idle l') : B.loose (l ++ l') o :=
  have ⟨l, last, e, idle', h⟩ := h; ⟨l, last ++ l', by simp [e], idle_append.2 ⟨idle', idle⟩, h⟩

theorem loose.prepend (h : B.loose l o) (hB : B.Absorbs) (idle : Idle first) : B.loose (first ++ l) o := by
  obtain ⟨l, last, rfl, idle', h⟩ := h
  obtain rfl | absorbed := hB first l o idle h
  exacts [⟨[], first ++ last, by simp, idle_append.2 ⟨idle, idle'⟩, h⟩, ⟨_, last, by simp, idle', absorbed⟩]

theorem absorbs_framed (B : Behavior (Sight ar) α) : B.framed.Absorbs :=
  fun first _ _ idle ⟨first', l, e, idle', h⟩ => .inr ⟨first ++ first', l, by simp [e], idle_append.2 ⟨idle, idle'⟩, h⟩

theorem to_framed (h : B l o) : B.framed l o := ⟨[], l, rfl, idle_nil, h⟩

theorem Absorbs.rounds {B : σ → Behavior (Sight ar) (σ ⊕ α)} (h : ∀ s, (B s).Absorbs) (s) : (Rounds B s).Absorbs := by
  intro first l o idle run
  induction run with
  | within one => exact (h _ _ _ _ idle one).imp_right .within
  | last one => exact (h _ _ _ _ idle one).imp_right .last
  | ended one => exact (h _ _ _ _ idle one).imp_right .ended
  | more one rest ih =>
    obtain rfl | absorbed := h _ _ _ _ idle one
    · exact ih.imp (by simp) fun rest => .more (es := []) one rest
    · exact .inr (List.append_assoc .. ▸ .more absorbed rest)

/-- A round, idle events, further rounds. -/
theorem loose.more {B : σ → Behavior (Sight ar) (σ ⊕ α)} (hB : ∀ s, (B s).Absorbs) {s s'}
    (one : (B s).loose l (some (.inl s'))) (rest : loose (Rounds B s') l' o) : loose (Rounds B s) (l ++ l') o := by
  obtain ⟨l, last, rfl, idle, one⟩ := one
  obtain ⟨l', last', e, idle', rest⟩ := rest.prepend (Absorbs.rounds hB s') idle
  exact ⟨l ++ l', last', by rw [List.append_assoc, e, List.append_assoc], idle', .more one rest⟩

end Behavior

open Behavior

/-- Calls and records absorb idle events. -/
structure Display.Absorbs (D : Display S (Sight ar)) : Prop where
  call : ∀ q, (D.call q).Absorbs
  note : ∀ v, (D.note v).Absorbs

namespace Display

variable {D : Display S (Sight ar)}

theorem absorbs_onMachine (B : ∀ q, Behavior (Sight ar) (S.Answer q)) : (onMachine B).Absorbs :=
  ⟨fun _ => absorbs_framed _, fun _ => absorbs_framed _⟩

theorem Absorbs.shown (h : D.Absorbs) (t : Alg S α) : (t.Shown D).Absorbs := by
  induction t with
  | pure => exact fun _ _ _ _ run => .inl run.1
  | ask q => exact h.call q
  | note v => exact h.note v
  | loop b s ih => exact .rounds ih s
  | bind t k ih ih' =>
    rintro first _ o idle (⟨run, rfl⟩ | ⟨l₁, a, l₂, run, rest, rfl⟩)
    · exact (ih _ _ _ idle run).imp_right fun run => .inl ⟨run, rfl⟩
    obtain rfl | absorbed := ih _ _ _ idle run
    · exact (ih' a _ _ _ idle rest).imp_right fun rest => .inr ⟨[], a, _, run, rest, rfl⟩
    · exact .inr (.inr ⟨_, a, l₂, absorbed, rest, by simp⟩)

end Display

/-! ## Loops of computations -/

namespace Machine

open Crypto.Comp

variable {fair : Exchange ar.inLen ar.outLen → Prop} {w : ℕ} {turn : σ → Comp (Rec ar) (σ ⊕ β)}

/-- The paths of the loop with the body `turn`. -/
inductive Turns {Ω Ξ : Type} {Θ : QSig Ω Ξ} (turn : σ → Comp Θ (σ ⊕ β)) : σ → Trace Θ → β → Prop
  | last {s p b} : (turn s).Path p (.inr b) → Turns turn s p b
  | more {s p s' p' b} : (turn s).Path p (.inl s') → Turns turn s' p' b → Turns turn s (p ++ p') b

private theorem Turns.opening {s p b} (h : Turns turn s p b) : ∃ p₁ y p₂, (turn s).Path p₁ y ∧
    y.elim (Turns turn · p₂ b) (fun b' => p₂ = [] ∧ b = b') ∧ p = p₁ ++ p₂ := by
  cases h with
  | last one => exact ⟨_, _, [], one, ⟨rfl, rfl⟩, by simp⟩
  | more one rest => exact ⟨_, _, _, one, rest, rfl⟩

/-- The rounds of the computation are rounds of `B`, as long as the states are related by `R`. -/
theorem Exhibits.turns {τ : Type} {B : τ → Behavior (Sight ar) (τ ⊕ α)} {R : σ → τ → Prop} {Q : β → α → Prop}
    (scope : ∀ s, (turn s).Scoped w) (hB : ∀ u, (B u).Absorbs)
    (h : ∀ s u, R s u → Exhibits fair w (turn s).Path fun l y => ∃ z, (B u).loose l (some z) ∧ Sum.LiftRel R Q y z)
    {s u} (start : R s u) :
    Exhibits fair w (Turns turn s) fun l b => ∃ a, loose (Rounds B u) l (some a) ∧ Q b a := by
  intro T hT p b path live
  have round {s u T} (rel : R s u) (hT : ∀ r ∈ T, ∃ p b, Turns turn s p b ∧ Live fair w p ∧ eventsOf w p <+: r) :=
    h s u rel T fun r hr => by
      obtain ⟨_, _, path, live, begins⟩ := hT r hr
      obtain ⟨p₁, y, p₂, one, -, rfl⟩ := path.opening
      exact ⟨p₁, y, one, live.left, (List.prefix_append ..).trans (eventsOf_append .. ▸ begins)⟩
  induction path generalizing T u with
  | last one =>
    obtain ⟨_, run, _ | rel⟩ := round start hT _ _ one live
    exact ⟨_, run.mono fun _ => .last, rel⟩
  | more one _ ih =>
    obtain ⟨_, run, rel | _⟩ := round start hT _ _ one live.left
    have back := widthAfter_of_scoped (scope _) one
    have later := Exhibits.residual (fun r hr => (hT r hr).imp fun _ => .imp fun _ => .imp_left Turns.opening) one
    obtain ⟨a, rest, out⟩ := ih rel _ (back ▸ later :) (back ▸ live.right :)
    exact ⟨a, by rw [eventsOf_append, annotate_append, back]; exact run.more hB rest, out⟩

end Machine

/-! ## Executions -/

variable [DecidableEq Ω] {fair : Exchange ar.inLen ar.outLen → Prop} {ps : List ℕ} {m m' : ℕ}
  {input : List Word} {P : Prog Ω Empty} {B : Behavior (Sight ar) α} {spells : BitVec m → α → Prop}

/-- A wider behavior, another reading of the output. -/
theorem Executes.mono (h : Executes ar fair ps input P B spells) {B' : Behavior (Sight ar) β}
    {spells' : BitVec m → β → Prop} (le : ∀ l a r, B l (some a) → spells r a → ∃ b, B'.loose l (some b) ∧ spells' r b) :
    Executes ar fair ps input P B' spells' := by
  obtain ⟨P', silent, h⟩ := h
  refine ⟨P', silent, fun O r es occurs => ?_⟩
  obtain ⟨l, last, a, e, idle, run, out⟩ := h O r es occurs
  obtain ⟨b, run, out⟩ := le l a r run out
  obtain ⟨l', last', e', idle', run⟩ := run.append idle
  exact ⟨l', last', b, e.trans e', idle', run, out⟩

theorem Occurs.width {P' : Prog (Adjoin Ω) Empty} {O} {r : BitVec m}
    {es} (h : Occurs ar fair ps input P' O r es) (m') :
    ∃ r' : BitVec m', Occurs ar fair ps input P' O r' es ∧ ∀ i < m, i < m' → r'.getLsbD i = r.getLsbD i := by
  obtain ⟨fuel, c, mem, halted, weight, isFair, rfl⟩ := h
  refine ⟨_, ⟨fuel, c, mem, halted, weight, isFair, rfl⟩, fun i hi hi' => ?_⟩
  rw [getLsbD_readBits _ _ _ _ hi, getLsbD_readBits _ _ _ _ hi']

/-- Another number of output bits is read. -/
theorem Executes.width (h : Executes ar fair ps input P B spells) {spells' : BitVec m' → α → Prop}
    (le : ∀ r r' a, (∀ i < m', i < m → r.getLsbD i = r'.getLsbD i) → spells r a → spells' r' a) :
    Executes ar fair ps input P B spells' := by
  obtain ⟨P', silent, h⟩ := h
  refine ⟨P', silent, fun O r' es occurs => ?_⟩
  obtain ⟨r, occurs', same⟩ := occurs.width m
  obtain ⟨l, last, a, e, idle, run, out⟩ := h O r es occurs'
  refine ⟨l, last, a, Eq.trans (congrArg (annotate · es) (Set.ext fun _ => ?_)) e, idle, run, le r r' a same out⟩
  exact ⟨fun ⟨_, h⟩ => (h.width m).imp fun _ => And.left, fun ⟨_, h⟩ => (h.width m').imp fun _ => And.left⟩

end QL
