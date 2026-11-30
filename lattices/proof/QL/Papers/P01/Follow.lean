/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.FollowLines
public import QL.Papers.P01.TwoOracles

/-! # Rules for procedures: what they show and return, and the texts whose executions they allow -/

public section

namespace QL.P01

namespace Procedure

variable {α β γ σ τ I : Type} {O : I → Type} {t : Procedure α} {k : α → Procedure β} {ok : Event → Prop}
  {P : α → Prop} {Q : β → Prop} {e : Event}

theorem bind_iff {l o} : (t >>= k) l o ↔
    t l none ∧ o = none ∨ ∃ l₁ a l₂, t l₁ (some a) ∧ k a l₂ o ∧ l = l₁ ++ l₂ := .rfl

theorem map_eq (f : α → β) : f <$> t = t >>= fun a => pure (f a) := rfl

/-! ## Events and outputs -/

/-- All events are `ok`, and all outputs have the property `P`. -/
@[expose] def Keeps (t : Procedure α) (ok : Event → Prop) (P : α → Prop) : Prop :=
  ∀ l o, t l o → (∀ e ∈ l, ok e) ∧ ∀ a ∈ o, P a

namespace Keeps

theorem any {p : α → Prop} (h : ∀ a, p a → P a) : (any p).Keeps ok P :=
  fun _ _ run => ⟨run.1 ▸ nofun, fun a mem => h a (run.2 a mem)⟩

theorem pure {a : α} (h : P a) : (pure a : Procedure α).Keeps ok P := any fun _ e => e ▸ h

theorem mark (h : ok e) : (mark e).Keeps ok ⊤ := by
  rintro _ _ (rfl | ⟨rfl, rfl⟩) <;> simp [h]

theorem bind (h : t.Keeps ok P) (h' : ∀ a, P a → (k a).Keeps ok Q) : (t >>= k).Keeps ok Q := by
  rintro _ _ (⟨run, rfl⟩ | ⟨_, a, _, run, run', rfl⟩)
  · exact ⟨(h _ _ run).1, nofun⟩
  · have rest := h' a ((h _ _ run).2 a rfl) _ _ run'
    exact ⟨List.forall_mem_append.2 ⟨(h _ _ run).1, rest.1⟩, rest.2⟩

theorem any_bind {p : α → Prop} (h : ∀ a, p a → (k a).Keeps ok Q) : (Procedure.any p >>= k).Keeps ok Q :=
  (any fun _ => id).bind h

theorem mono {ok' : Event → Prop} {P' : α → Prop} (h : t.Keeps ok P) (events : ∀ e, ok e → ok' e)
    (out : ∀ a, P a → P' a) : t.Keeps ok' P' :=
  fun l o run => ⟨fun e mem => events e ((h l o run).1 e mem), fun a mem => out a ((h l o run).2 a mem)⟩

theorem imp {P' : α → Prop} (h : t.Keeps ok P) (out : ∀ a, P a → P' a) : t.Keeps ok P' := h.mono (fun _ => id) out

theorem map {f : α → β} (h : t.Keeps ok fun a => Q (f a)) : (f <$> t).Keeps ok Q := h.bind fun _ => pure

theorem loop {body : σ → Procedure (σ ⊕ α)} (inv : σ → Prop) {s} (start : inv s)
    (round : ∀ s, inv s → (body s).Keeps ok (Sum.elim inv P)) : (loop body s).Keeps ok P := by
  intro l o run
  induction run with
  | within one | ended one => exact ⟨(round _ start _ _ one).1, nofun⟩
  | last one => exact ⟨(round _ start _ _ one).1, fun _ e => Option.some.inj e ▸ (round _ start _ _ one).2 _ rfl⟩
  | more one _ ih =>
    have rest := ih ((round _ start _ _ one).2 _ rfl)
    exact ⟨List.forall_mem_append.2 ⟨(round _ start _ _ one).1, rest.1⟩, rest.2⟩

/-- The invariant reads the members that have been visited. -/
theorem forEachUntil {f : β → σ → Procedure (σ ⊕ α)} {l : List β} (inv : List β → σ → Prop) {s} (start : inv [] s)
    (round : ∀ u x v s, l = u ++ x :: v → inv u s → (f x s).Keeps ok (Sum.elim (inv (u ++ [x])) P)) :
    (forEachUntil f l s).Keeps ok (Sum.elim (inv l) P) := by
  suffices ∀ v u s, l = u ++ v → inv u s → (Procedure.forEachUntil f v s).Keeps ok (Sum.elim (inv l) P) from
    this l [] s rfl start
  intro v
  induction v with
  | nil => exact fun u s e now => pure (by simpa [e] using now)
  | cons x v ih =>
    refine fun u s e now => (round u x v s e now).bind ?_
    rintro (s' | a) h
    exacts [ih _ s' (by simp [e]) h, pure h]

theorem foldlM {f : σ → β → Procedure σ} {l : List β} (inv : List β → σ → Prop) {s} (start : inv [] s)
    (round : ∀ u x v s, l = u ++ x :: v → inv u s → (f s x).Keeps ok (inv (u ++ [x]))) :
    (l.foldlM f s).Keeps ok (inv l) := by
  suffices ∀ v u s, l = u ++ v → inv u s → (v.foldlM f s).Keeps ok (inv l) from this l [] s rfl start
  intro v
  induction v with
  | nil => exact fun u s e now => pure (by simpa [e] using now)
  | cons x v ih => exact fun u s e now => (round u x v s e now).bind fun s' h => ih _ s' (by simp [e]) h

theorem call [Enc I] [Enc α] (q : I) : (call q : Procedure α).Keeps (·.isBit) ⊤ := by
  rintro l o ⟨answer, begins, -⟩
  refine ⟨fun e mem => ?_, fun _ _ => trivial⟩
  have := begins.subset mem
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at this
  obtain (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | rfl := this <;> rfl

theorem computes {ask : ∀ q, Procedure (O q)} {fine : I → Prop} (h : ∀ q, (ask q).Keeps ok ⊤) :
    (computes ask fine P).Keeps ok P := by
  refine loop ⊤ trivial fun _ _ => any_bind ?_
  rintro (q | a) good
  exacts [(h q).bind fun _ _ => pure trivial, pure good]

end Keeps

/-! ## Numbers of events -/

/-- The event `e` is shown at most `n` times, and `rest a` times are left when `a` is returned. -/
@[expose] def Spends (t : Procedure α) (e : Event) (n : ℕ) (rest : α → ℕ) : Prop :=
  ∀ l o, t l o → l.count e + o.elim 0 rest ≤ n

namespace Spends

variable {n : ℕ} {rest : α → ℕ} {rest' : β → ℕ}

theorem of_keeps (h : t.Keeps (· ≠ e) fun a => rest a ≤ n) : t.Spends e n rest := fun l o run => by
  rw [List.count_eq_zero.2 fun mem => (h l o run).1 e mem rfl, zero_add]
  cases o
  exacts [n.zero_le, (h l _ run).2 _ rfl]

theorem mark : (mark e).Spends e (n + 1) fun _ => n := by
  rintro _ o (rfl | ⟨rfl, rfl⟩)
  · cases o <;> simp [add_comm]
  · simp

theorem bind (h : t.Spends e n rest) (out : t.Keeps ⊤ P) (h' : ∀ a, P a → (k a).Spends e (rest a) rest') :
    (t >>= k).Spends e n rest' := by
  rintro _ o (⟨run, rfl⟩ | ⟨_, a, _, run, run', rfl⟩)
  · exact h _ _ run
  · have first := h _ _ run
    have second := h' a ((out _ _ run).2 a rfl) _ _ run'
    simp only [Option.elim_some, List.count_append] at first ⊢
    omega

/-- A first part that does not show the event. -/
theorem quiet_bind (h : t.Keeps (· ≠ e) P) (h' : ∀ a, P a → (k a).Spends e n rest') : (t >>= k).Spends e n rest' :=
  bind (rest := fun _ => n) (of_keeps (h.imp fun _ _ => le_rfl)) (h.mono (fun _ _ => trivial) fun _ => id) h'

theorem mono {n'} (h : t.Spends e n rest) (le : n ≤ n') : t.Spends e n' rest := fun l o run => (h l o run).trans le

theorem loop {body : σ → Procedure (σ ⊕ α)} (inv : σ → Prop) (left : σ → ℕ) {s} (start : inv s)
    (keeps : ∀ s, inv s → (body s).Keeps ⊤ (Sum.elim inv ⊤))
    (round : ∀ s, inv s → (body s).Spends e (left s) (Sum.elim left rest)) : (loop body s).Spends e (left s) rest := by
  intro l o run
  induction run with
  | within one | last one => exact round _ start _ _ one
  | ended one => exact (Nat.add_le_add_left (Nat.zero_le _) _).trans (round _ start _ _ one)
  | more one _ ih =>
    have first := round _ start _ _ one
    have later := ih ((keeps _ start _ _ one).2 _ rfl)
    simp only [Option.elim_some, Sum.elim_inl, List.count_append] at first ⊢
    omega

theorem count_le (h : t.Spends e n rest) {l o} (run : t l o) : l.count e ≤ n := le_self_add.trans (h l o run)

end Spends

end Procedure

/-! ## Texts -/

open Procedure Alg

section Refines

variable {S : Interface} {D : Display S Event} {α β α' β' σ σ' : Type}

/-- Each execution in `B` shows what an execution of `p` shows, and the outputs are related. -/
@[expose] def Refines (B : Behavior Event α) (p : Procedure α') (R : α → α' → Prop) : Prop :=
  ∀ l o, B l o → ∃ l' o', p l' o' ∧ l'.filter Event.isShown = l ∧ Option.Rel R o o'

/-- A record shows the event that happens at its line, if there is one. -/
@[expose] def lineSeen (v : BinaryTree) : Behavior Event Unit :=
  .once fun _ l => (∃ e : Event, e.IsLine v ∧ l = [e]) ∨ (∀ e : Event, ¬e.IsLine v) ∧ l = []

theorem Uncounted.not_isLine {v} (h : Uncounted v) : ∀ e : Event, ¬e.IsLine v
  | .descentStep, ⟨a, e⟩ | .newSubmodule, ⟨a, e⟩ => h _ (by simp) a e
  | .outerIteration, e => h _ (by simp) (enc true) e
  | .approx D, ⟨a, b, c, e⟩ => h _ (by simp) (enc (a, b, D, c)) e

theorem Event.IsLine.unique {v} {e e' : Event} (h : e.IsLine v) (h' : e'.IsLine v) : e = e' := by
  have line {l l' : List ℕ} {a a' : BinaryTree} (e : enc (l, a) = enc (l', a')) : l = l' ∧ a = a' :=
    Prod.mk.inj (Enc.Injective.inj e)
  match e, e', h, h' with
  | .descentStep, .descentStep, _, _ | .outerIteration, .outerIteration, _, _
  | .newSubmodule, .newSubmodule, _, _ => rfl
  | .approx D, .approx D', ⟨a, b, c, e⟩, ⟨a', b', c', e'⟩ =>
    have same : ((a, b, D, c) : _ × _ × ℕ × _) = (a', b', D', c') := Enc.Injective.inj (line (e.symm.trans e')).2
    exact congrArg (Event.approx ·.2.2.1) same
  | .descentStep, .outerIteration, ⟨_, e⟩, e' | .newSubmodule, .outerIteration, ⟨_, e⟩, e'
  | .approx _, .outerIteration, ⟨_, _, _, e⟩, e' | .outerIteration, .descentStep, e, ⟨_, e'⟩
  | .outerIteration, .newSubmodule, e, ⟨_, e'⟩ | .outerIteration, .approx _, e, ⟨_, _, _, e'⟩
  | .descentStep, .newSubmodule, ⟨_, e⟩, ⟨_, e'⟩ | .newSubmodule, .descentStep, ⟨_, e⟩, ⟨_, e'⟩
  | .descentStep, .approx _, ⟨_, e⟩, ⟨_, _, _, e'⟩ | .newSubmodule, .approx _, ⟨_, e⟩, ⟨_, _, _, e'⟩
  | .approx _, .descentStep, ⟨_, _, _, e⟩, ⟨_, e'⟩ | .approx _, .newSubmodule, ⟨_, _, _, e⟩, ⟨_, e'⟩ =>
    exact absurd (line (e.symm.trans e')).1 (by decide)

/-- No outer iteration begins when the test fails. -/
theorem not_isLine_failed : ∀ e : Event, ¬e.IsLine (enc ([17, 15, 2, 1], false))
  | .descentStep, ⟨_, e⟩ | .newSubmodule, ⟨_, e⟩ | .approx _, ⟨_, _, _, e⟩ =>
    absurd (Enc.Injective.inj (α := List ℕ) (BinaryTree.cons.inj e).1) (by simp)
  | .outerIteration, e => nomatch Enc.Injective.inj (α := Bool) (BinaryTree.cons.inj e).2

private theorem lineSeen_nil {v l o} (none : ∀ e : Event, ¬e.IsLine v) (run : lineSeen v l o) : l = [] := by
  obtain ⟨rfl, -⟩ | ⟨_, ⟨e, line, -⟩ | ⟨-, rfl⟩, -⟩ := run
  exacts [rfl, (none e line).elim, rfl]

/-- Records are seen by their lines; calls may be seen before they have begun and before they have returned. -/
structure Quiet (D : Display S Event) : Prop where
  note : D.note = lineSeen
  call : ∀ q, D.call q [] none
  ends : ∀ q l a, D.call q l (some a) → D.call q l none

theorem Quiet.seen (h : Quiet D) {v l o} (run : (Alg.note v).Shown D l o) : lineSeen v l o :=
  h.note ▸ (run : D.note v l o)

theorem Quiet.starts (h : Quiet D) : D.Starts := ⟨h.call, fun _ => h.note ▸ .inl ⟨rfl, rfl⟩⟩

variable {t : Alg S α} {k : α → Alg S β} {p : Procedure α'} {k' : α' → Procedure β'} {R : α → α' → Prop}
  {Q : β → β' → Prop} {B : Behavior Event β}

theorem Quiet.shorter (quiet : Quiet D) {l a} (run : t.Shown D l (some a)) : t.Shown D l none := by
  induction run using Shown.induction with
  | pure => exact ⟨rfl, nofun⟩
  | ask call => exact quiet.ends _ _ _ call
  | note noted =>
    rw [Shown, quiet.note]
    obtain ⟨-, ⟨⟩⟩ | ⟨_, seen, -⟩ := quiet.note ▸ noted
    exact .inr ⟨(), seen, nofun⟩
  | bind first _ _ rest => exact first.bind rest
  | last one => exact Behavior.Rounds.ended one
  | more one _ _ rest => exact one.more rest

/-- The calls are carried out by texts. -/
theorem Quiet.withCalls (quiet : Quiet D) {S' : Interface} (h : ∀ q : S'.Query, Alg S (S'.Answer q)) :
    Quiet (D.withCalls fun q => (h q).Shown D) :=
  ⟨quiet.note, fun _ => Shown.start quiet.starts _, fun _ _ _ => quiet.shorter⟩

/-- A text without calls and without counted lines shows nothing. -/
theorem Quiet.nil (quiet : Quiet D) (asks : t.Asks ⊤ ⊥) (free : t.Notes ⊤ Uncounted) {l o} (run : t.Shown D l o) :
    l = [] := by
  have any : D.Answers ⊤ := fun _ _ _ _ => trivial
  induction t generalizing l with
  | pure => exact run.1
  | ask q => exact (asks q rfl).elim
  | note v => exact lineSeen_nil (free v rfl).not_isLine (quiet.seen run)
  | bind t k ih ih' =>
    have early {l o} := @ih (fun q h => asks q (.inl h)) (fun v h => free v (.inl h)) l o
    obtain ⟨run, rfl⟩ | ⟨_, a, _, first, rest, rfl⟩ := run
    · exact early run
    · rw [early first, ih' a (fun q h => asks q (.inr ⟨a, first.out any, h⟩))
        (fun v h => free v (.inr ⟨a, first.out any, h⟩)) rest, List.append_nil]
  | loop c s ih =>
    replace run : Behavior.Rounds (fun s => (c s).Shown D) s l o := run
    induction run with
    | within one | last one | ended one =>
      exact ih _ (fun q h => asks q ⟨_, .refl, h⟩) (fun v h => free v ⟨_, .refl, h⟩) one
    | more one _ rest =>
      rw [ih _ (fun q h => asks q ⟨_, .refl, h⟩) (fun v h => free v ⟨_, .refl, h⟩) one,
        rest (fun q ⟨x, reach, h⟩ => asks q ⟨x, reach.head (one.out any), h⟩)
          fun v ⟨x, reach, h⟩ => free v ⟨x, reach.head (one.out any), h⟩, List.append_nil]

theorem Quiet.plain (quiet : Quiet D) {a} (h : t.Plain a) (free : t.Notes ⊤ Uncounted) {l o} (run : t.Shown D l o) :
    l = [] ∧ ∀ b ∈ o, b = a :=
  ⟨quiet.nil (h.asks _ ⊥) free run, fun b e => h.sure _ b ((e ▸ run).out (ans := ⊤) fun _ _ _ _ => trivial)⟩

namespace Refines

theorem imp {B : Behavior Event α} {R' : α → α' → Prop} (h : Refines B p R) (le : ∀ a a', R a a' → R' a a') :
    Refines B p R' := fun l o run =>
  have ⟨l', o', run', seen, rel⟩ := h l o run
  ⟨l', o', run', seen, by cases rel; exacts [.some (le _ _ ‹_›), .none]⟩

theorem anti {B B' : Behavior Event α} (h : Refines B p R) (le : ∀ l o, B' l o → B l o) : Refines B' p R :=
  fun l o run => h l o (le l o run)

/-- What is known of the outputs on the left may be used. -/
theorem and {B : Behavior Event α} {P : α → Prop} (h : Refines B p R) (out : ∀ l a, B l (some a) → P a) :
    Refines B p fun a a' => R a a' ∧ P a := fun l o run =>
  have ⟨l', o', run', seen, rel⟩ := h l o run
  ⟨l', o', run', seen, by cases rel; exacts [.some ⟨‹_›, out _ _ run⟩, .none]⟩

theorem bind (h : Refines (t.Shown D) p R) (h' : ∀ a a', R a a' → Refines ((k a).Shown D) (k' a') Q) :
    Refines ((t.bind k).Shown D) (p >>= k') Q := by
  rintro _ o (⟨run, rfl⟩ | ⟨_, a, _, run, run', rfl⟩)
  · obtain ⟨l', _, first, seen, ⟨⟩⟩ := h _ _ run
    exact ⟨l', none, .inl ⟨first, rfl⟩, seen, .none⟩
  · obtain ⟨l₁, _, first, rfl, ⟨rel⟩⟩ := h _ _ run
    obtain ⟨l₂, o', second, rfl, rel'⟩ := h' a _ rel _ _ run'
    exact ⟨_, o', .inr ⟨l₁, _, l₂, first, second, rfl⟩, List.filter_append .., rel'⟩

/-- The procedure chooses a value. -/
theorem any_bind {good : α' → Prop} (a : α') (fine : good a) (h : Refines B (k' a) Q) : Refines B (any good >>= k') Q :=
  fun l o run =>
    have ⟨l', o', run', seen, rel⟩ := h l o run
    ⟨l', o', .inr ⟨[], a, l', ⟨rfl, fun _ e => Option.some.inj e ▸ fine⟩, run', rfl⟩, seen, rel⟩

theorem mark_bind {e : Event} {k' : Unit → Procedure β'} (unseen : e.isShown = false) (h : Refines B (k' ()) Q) :
    Refines B (mark e >>= k') Q := fun l o run =>
  have ⟨l', o', run', seen, rel⟩ := h l o run
  ⟨e :: l', o', .inr ⟨[e], (), l', .inl rfl, run', rfl⟩, by simpa [unseen] using seen, rel⟩

/-- A text without calls returns a value that the procedure allows. -/
theorem any (quiet : Quiet D) {a} (h : t.Plain a) {good : α' → Prop} {a'} (fine : good a') (rel : R a a')
    (free : t.Notes ⊤ Uncounted := by uncounted) : Refines (t.Shown D) (Procedure.any good) R := fun l o run => by
  obtain ⟨rfl, same⟩ := quiet.plain h free run
  cases o
  · exact ⟨[], none, ⟨rfl, nofun⟩, rfl, .none⟩
  · exact ⟨[], some a', ⟨rfl, fun _ e => Option.some.inj e ▸ fine⟩, rfl, .some (same _ rfl ▸ rel)⟩

theorem pure (quiet : Quiet D) {a} (h : t.Plain a) {a'} (rel : R a a') (free : t.Notes ⊤ Uncounted := by uncounted) :
    Refines (t.Shown D) (pure a') R := any quiet h rfl rel free

/-- The text begins with a part without calls. -/
theorem plain_bind (quiet : Quiet D) {a} (h : t.Plain a) {p : Procedure β'} (h' : Refines ((k a).Shown D) p Q)
    (free : t.Notes ⊤ Uncounted := by uncounted) : Refines ((t.bind k).Shown D) p Q := by
  refine h'.anti ?_
  rintro _ o (⟨run, rfl⟩ | ⟨_, _, _, run, run', rfl⟩)
  · exact (quiet.plain h free run).1 ▸ Shown.start quiet.starts _
  · obtain ⟨rfl, same⟩ := quiet.plain h free run
    exact same _ rfl ▸ run'

/-- A line at which no event happens. -/
theorem line_bind (quiet : Quiet D) [Enc α] {line} {a : α} (none : ∀ e : Event, ¬e.IsLine (enc (line, a)))
    {p : Procedure β'} (h' : Refines ((k a).Shown D) p Q) : Refines (((Alg.step line a).bind k).Shown D) p Q := by
  refine h'.anti ?_
  rintro _ o (⟨⟨run, -⟩ | ⟨_, _, _, run, ⟨rfl, -⟩, rfl⟩, rfl⟩ |
    ⟨_, _, _, ⟨-, ⟨⟩⟩ | ⟨_, _, _, run, ⟨rfl, same⟩, rfl⟩, run', rfl⟩)
  all_goals obtain rfl := lineSeen_nil none (quiet.seen run)
  exacts [Shown.start quiet.starts _, Shown.start quiet.starts _, same _ rfl ▸ run']

theorem step_bind (quiet : Quiet D) [Enc α] {line} {a : α} {p : Procedure β'} (h' : Refines ((k a).Shown D) p Q)
    (free : Uncounted (enc (line, a)) := by exact .step (by decide)) :
    Refines (((Alg.step line a).bind k).Shown D) p Q := line_bind quiet free.not_isLine h'

/-- The line at which the event `e` happens. -/
theorem step_mark (quiet : Quiet D) [Enc α] {line} {a : α} {e : Event} {k' : Unit → Procedure β'}
    (h' : Refines ((k a).Shown D) (k' ()) Q) (at_line : e.IsLine (enc (line, a))) :
    Refines (((Alg.step line a).bind k).Shown D) (mark e >>= k') Q := by
  have shown : e.isShown := by cases e <;> first | rfl | exact at_line.elim
  have seen {l o} (run : (Alg.note (enc (line, a))).Shown D l o) : l = [e] ∨ l = [] ∧ o = none := by
    obtain nothing | ⟨_, ⟨_, line, rfl⟩ | ⟨none, -⟩, -⟩ := quiet.seen run
    exacts [.inr nothing, .inl (line.unique at_line ▸ rfl), (none e at_line).elim]
  rintro _ o (⟨⟨run, -⟩ | ⟨_, _, _, run, ⟨rfl, -⟩, rfl⟩, rfl⟩ |
    ⟨_, _, _, ⟨-, ⟨⟩⟩ | ⟨_, _, _, run, ⟨rfl, same⟩, rfl⟩, run', rfl⟩)
  · obtain rfl | ⟨rfl, -⟩ := seen run
    exacts [⟨_, none, .inl ⟨.inl rfl, rfl⟩, by simp [shown], .none⟩, ⟨_, none, .inl ⟨.inr ⟨rfl, rfl⟩, rfl⟩, rfl, .none⟩]
  · obtain rfl | ⟨-, ⟨⟩⟩ := seen run
    exact ⟨_, none, .inl ⟨.inl rfl, rfl⟩, by simp [shown], .none⟩
  · obtain rfl | ⟨-, ⟨⟩⟩ := seen run
    obtain ⟨l', o', rest, rfl, rel⟩ := h' _ _ (same _ rfl ▸ run')
    exact ⟨e :: l', o', .inr ⟨[e], (), l', .inl rfl, rest, rfl⟩, by simp [shown], rel⟩

theorem tick_bind (quiet : Quiet D) {k : Unit → Alg S β} {p : Procedure β'} (h' : Refines ((k ()).Shown D) p Q) :
    Refines ((tick.bind k).Shown D) p Q := by
  refine h'.anti ?_
  rintro _ o (⟨run, rfl⟩ | ⟨_, _, _, run, run', rfl⟩)
  · exact shown_tick run ▸ Shown.start quiet.starts _
  · exact shown_tick run ▸ run'

/-- The procedure goes on without showing bits. -/
theorem bind_right {B : Behavior Event α} {Q : α → β' → Prop} (h : Refines B p R)
    (h' : ∀ a a', R a a' → ∃ l b, k' a' l (some b) ∧ l.filter Event.isShown = [] ∧ Q a b) : Refines B (p >>= k') Q := by
  intro l o run
  obtain ⟨l', _, first, seen, ⟨rel⟩ | _⟩ := h l o run
  · obtain ⟨l₂, b, second, none, rel'⟩ := h' _ _ rel
    exact ⟨l' ++ l₂, some b, .inr ⟨_, _, _, first, second, rfl⟩, by simp [seen, none], .some rel'⟩
  · exact ⟨l', none, .inl ⟨first, rfl⟩, seen, .none⟩

theorem map {B : Behavior Event α} {f : α' → β'} {Q : α → β' → Prop} (h : Refines B p fun a a' => Q a (f a')) :
    Refines B (f <$> p) Q := h.bind_right fun _ _ rel => ⟨[], _, ⟨rfl, by simp⟩, rfl, rel⟩

/-- The text goes on without calls. -/
theorem bind_plain (quiet : Quiet D) {Q : β → α' → Prop} (h : Refines (t.Shown D) p R)
    (h' : ∀ a a', R a a' → ∃ b, (k a).Plain b ∧ Q b a') (free : ∀ a, (k a).Notes ⊤ Uncounted := by intro; uncounted) :
    Refines ((t.bind k).Shown D) p Q := by
  rintro _ o (⟨run, rfl⟩ | ⟨_, a, _, run, run', rfl⟩)
  · obtain ⟨l', _, first, seen, ⟨⟩⟩ := h _ _ run
    exact ⟨l', none, first, seen, .none⟩
  · obtain ⟨l', _, first, seen, ⟨rel⟩⟩ := h _ _ run
    obtain ⟨b, plain, rel'⟩ := h' a _ rel
    obtain ⟨rfl, same⟩ := quiet.plain plain (free a) run'
    cases o
    · obtain ⟨l', _, first, seen, ⟨⟩⟩ := h _ _ (quiet.shorter run)
      exact ⟨l', none, first, by simpa using seen, .none⟩
    · exact ⟨l', _, first, by simpa using seen, .some (same _ rfl ▸ rel')⟩

theorem loop {c : σ → Alg S (σ ⊕ α)} {c' : σ' → Procedure (σ' ⊕ α')} (I : σ → σ' → Prop) {s s'} (start : I s s')
    (round : ∀ s s', I s s' → Refines ((c s).Shown D) (c' s') (Sum.LiftRel I R)) :
    Refines ((Alg.loop c s).Shown D) (loop c' s') R := by
  intro l o run
  replace run : Behavior.Rounds (fun s => (c s).Shown D) s l o := run
  induction run generalizing s' with
  | within one =>
    obtain ⟨l', _, one, seen, ⟨⟩⟩ := round _ _ start _ _ one
    exact ⟨l', none, .within one, seen, .none⟩
  | last one =>
    obtain ⟨l', _, one, seen, ⟨_ | rel⟩⟩ := round _ _ start _ _ one
    exact ⟨l', _, .last one, seen, .some rel⟩
  | ended one =>
    obtain ⟨l', _, one, seen, ⟨_ | _⟩⟩ := round _ _ start _ _ one
    exact ⟨l', none, .ended one, seen, .none⟩
  | more one _ ih =>
    obtain ⟨l', _, one, rfl, ⟨⟨rel⟩⟩⟩ := round _ _ start _ _ one
    obtain ⟨l₂, o', rest, rfl, rel'⟩ := ih rel
    exact ⟨_, o', .more one rest, List.filter_append .., rel'⟩

theorem forEachUntil (quiet : Quiet D) {γ γ' : Type} {f : γ → σ → Alg S (σ ⊕ α)} {f' : γ' → σ' → Procedure (σ' ⊕ α')}
    {l : List γ} {φ : γ → γ'} (I : List γ → σ → σ' → Prop) {s s'} (start : I [] s s')
    (round : ∀ u x v s s', l = u ++ x :: v → I u s s' →
      Refines ((f x s).Shown D) (f' (φ x) s') (Sum.LiftRel (I (u ++ [x])) R)) :
    Refines ((Alg.forEachUntil l s f).Shown D) (Procedure.forEachUntil f' (l.map φ) s') (Sum.LiftRel (I l) R) := by
  suffices ∀ v u s s', l = u ++ v → I u s s' → Refines ((Alg.forEachUntil v s f).Shown D)
    (Procedure.forEachUntil f' (v.map φ) s') (Sum.LiftRel (I l) R) from this l [] s s' rfl start
  intro v
  induction v with
  | nil =>
    refine fun u s s' e now => (pure quiet (.pure (a := .inl s)) (.inl (by simpa [e] using now))).anti fun l o run => ?_
    cases run with
    | within one | ended one => exact ⟨one.1, nofun⟩
    | last one => exact ⟨one.1, fun _ e => Option.some.inj e ▸ Sum.inr.inj (one.2 _ rfl)⟩
    | more one => cases one.2 _ rfl
  | cons x v ih =>
    intro u s s' e now
    refine (bind (k := Sum.elim (Alg.forEachUntil v · f) fun a => .pure (.inr a)) (round u x v s s' e now) ?_).anti
      fun l o run => ?_
    · rintro _ _ (rel | rel)
      exacts [ih _ _ _ (by simp [e]) rel, pure quiet .pure (.inr rel)]
    · cases run with
      | within one =>
        obtain ⟨one, -⟩ | ⟨_, _, _, one, ⟨rfl, -⟩, rfl⟩ := one
        exacts [.inl ⟨one, rfl⟩, .inl ⟨by simpa using quiet.shorter one, rfl⟩]
      | ended one =>
        obtain ⟨_, one, -⟩ := shown_map.1 one
        exact .inl ⟨quiet.shorter one, rfl⟩
      | last one =>
        obtain ⟨_ | _, first, ⟨⟩⟩ := shown_map.1 one
        exact .inr ⟨_, _, [], first, ⟨rfl, by simp⟩, (List.append_nil _).symm⟩
      | more one rest =>
        obtain ⟨_ | _, first, ⟨⟩⟩ := shown_map.1 one
        exact .inr ⟨_, _, _, first, rest, rfl⟩

theorem forEach (quiet : Quiet D) {γ γ' : Type} {f : γ → σ → Alg S σ} {f' : σ' → γ' → Procedure σ'}
    {l : List γ} {φ : γ → γ'} (I : List γ → σ → σ' → Prop) {s s'} (start : I [] s s')
    (round : ∀ u x v s s', l = u ++ x :: v → I u s s' → Refines ((f x s).Shown D) (f' s' (φ x)) (I (u ++ [x]))) :
    Refines ((Alg.forEach l s f).Shown D) ((l.map φ).foldlM f' s') (I l) := by
  suffices ∀ v u s s', l = u ++ v → I u s s' → Refines ((Alg.forEach v s f).Shown D)
    ((v.map φ).foldlM f' s') (I l) from this l [] s s' rfl start
  intro v
  induction v with
  | nil =>
    refine fun u s s' e now => (pure quiet (.pure (a := s)) (by simpa [e] using now)).anti fun l o run => ?_
    cases run with
    | within one | ended one => exact ⟨one.1, nofun⟩
    | last one => exact ⟨one.1, fun _ e => Option.some.inj e ▸ Sum.inr.inj (one.2 _ rfl)⟩
    | more one => cases one.2 _ rfl
  | cons x v ih =>
    intro u s s' e now
    refine (bind (k := (Alg.forEach v · f)) (round u x v s s' e now) fun _ _ rel => ih _ _ _ (by simp [e]) rel).anti
      fun l o run => ?_
    cases run with
    | within one =>
      obtain ⟨one, -⟩ | ⟨_, _, _, one, ⟨rfl, -⟩, rfl⟩ := one
      exacts [.inl ⟨one, rfl⟩, .inl ⟨by simpa using quiet.shorter one, rfl⟩]
    | ended one | last one => obtain ⟨_, -, ⟨⟩⟩ := shown_map.1 one
    | more one rest =>
      obtain ⟨_, first, ⟨⟩⟩ := shown_map.1 one
      exact .inr ⟨_, _, _, first, rest, rfl⟩

end Refines

end Refines

/-! ## The oracles of Part 3 -/

theorem Oracles.called_sample {N : ℕ} {ok : Event → Prop} (bits : ∀ e, e.isBit → ok e) (I) :
    ((Oracles.called N).sample I).Keeps ok ⊤ := (Keeps.call _).mono bits fun _ => id

theorem Oracles.called_plane {N : ℕ} {ok : Event → Prop} (bits : ∀ e, e.isBit → ok e) {q} (begins : ok (.plane q)) :
    ((Oracles.called N).plane q).Keeps ok ⊤ := (Keeps.mark begins).bind fun _ _ => (Keeps.call _).mono bits fun _ => id

/-- The calls to the sampling oracle are seen as executions of `sample`; random bits are not seen. -/
structure SeesSamples (D : Display SamplingAndCoins Event)
    (sample : ∀ I : SamplingInstance, Procedure (Fin I.rank → ℤ)) : Prop extends Quiet D where
  sample : ∀ I, Refines (D.call (.inl I)) (sample (ofGiven I)) Eq
  coins : ∀ n l o, D.call (.inr n) l o → l = []

/-- The same for both oracles. -/
structure Sees {k : ℕ} (D : Display (Two (EN k)) Event) (𝒪 : Oracles (2 ^ k)) : Prop extends Quiet D where
  sample : ∀ I, Refines (D.call (.inl (.inl I))) (𝒪.sample (ofGiven I)) Eq
  coins : ∀ n l o, D.call (.inl (.inr n)) l o → l = []
  plane : ∀ q, Refines (D.call (.inr q)) (𝒪.plane (writeQuery q)) fun a y => writeAnswer q a = y

/-- A text with a sampling oracle whose calls are valid and whose outputs are good is what «one computes» allows. -/
theorem SeesSamples.computes {D sample} (sees : SeesSamples D sample) {α α' : Type} {t : Alg SamplingAndCoins α} {n : ℕ}
    {good : α' → Prop} {R : α → α' → Prop} (asks : t.Asks ⊤ (OnInstance n))
    (sure : t.Sure ⊤ fun a => ∃ a', good a' ∧ R a a') (free : t.Notes ⊤ Uncounted := by uncounted) :
    Refines (t.Shown D) (Procedure.computes sample (·.IsValid) good) R := by
  let asking (l : List Event) : Prop := ∀ l' o, Procedure.computes sample (·.IsValid) good l' o →
    ∃ l₁, Procedure.computes sample (·.IsValid) good (l₁ ++ l') o ∧ l₁.filter Event.isShown = l
  let begun (l : List Event) : Prop :=
    ∃ l', Procedure.computes sample (·.IsValid) good l' none ∧ l'.filter Event.isShown = l
  have nil : asking [] := fun _ _ run => ⟨[], run, rfl⟩
  have idle : begun [] := ⟨[], .within (.inl ⟨⟨rfl, nofun⟩, rfl⟩), rfl⟩
  have append {l l'} (h : asking l) (h' : asking l') : asking (l ++ l') := fun _ o run => by
    obtain ⟨l₂, run, rfl⟩ := h' _ o run
    obtain ⟨l₁, run, rfl⟩ := h _ o run
    exact ⟨l₁ ++ l₂, by rwa [List.append_assoc], List.filter_append ..⟩
  have extend {l l'} (h : asking l) : begun l' → begun (l ++ l') := by
    rintro ⟨l₂, run, rfl⟩
    obtain ⟨l₁, run, rfl⟩ := h _ _ run
    exact ⟨_, run, List.filter_append ..⟩
  have whole {β : Type} {t : Alg SamplingAndCoins β} (asks : t.Asks ⊤ (OnInstance n)) (free : t.Notes ⊤ Uncounted)
      {l o} (run : t.Shown D l o) : o.elim (begun l) fun _ => asking l := by
    have quiet {β : Type} {o : Option β} : o.elim (begun []) fun _ => asking [] := by cases o <;> assumption
    have more {β : Type} {o : Option β} {l l'} (h : asking l) (h' : o.elim (begun l') fun _ => asking l') :
        o.elim (begun (l ++ l')) fun _ => asking (l ++ l') := by
      cases o
      exacts [extend h h', append h h']
    induction t generalizing l with
    | pure => exact run.1 ▸ quiet
    | note v => exact lineSeen_nil (free v rfl).not_isLine (sees.seen run) ▸ quiet
    | ask q =>
      obtain I | m := q
      · have valid : (ofGiven I).IsValid := isValid_iff.2 ⟨(asks _ rfl).1, (asks _ rfl).2.1⟩
        have chosen : any (Sum.elim (·.IsValid) good) [] (some (.inl (ofGiven I))) :=
          ⟨rfl, fun _ e => Option.some.inj e ▸ valid⟩
        obtain ⟨l', _, call, rfl, ⟨rfl⟩ | _⟩ := sees.sample I l o run
        · exact fun _ _ rest => ⟨l', .more (.inr ⟨[], _, l', chosen, .inr ⟨l', _, [], call, ⟨rfl, by simp⟩,
            (List.append_nil _).symm⟩, rfl⟩) rest, rfl⟩
        · exact ⟨l', .within (.inr ⟨[], _, l', chosen, .inl ⟨call, rfl⟩, rfl⟩), rfl⟩
      · exact sees.coins m l o run ▸ quiet
    | bind t k ih ih' =>
      obtain ⟨run, rfl⟩ | ⟨_, a, _, first, rest, rfl⟩ := run
      · exact ih (fun q h => asks q (.inl h)) (fun v h => free v (.inl h)) run
      · have out := first.out (ans := ⊤) fun _ _ _ _ => trivial
        exact more (ih (fun q h => asks q (.inl h)) (fun v h => free v (.inl h)) first)
          (ih' a (fun q h => asks q (.inr ⟨a, out, h⟩)) (fun v h => free v (.inr ⟨a, out, h⟩)) rest)
    | loop c s ih =>
      replace run : Behavior.Rounds (fun s => (c s).Shown D) s l o := run
      induction run with
      | within one | last one => exact ih _ (fun q h => asks q ⟨_, .refl, h⟩) (fun v h => free v ⟨_, .refl, h⟩) one
      | ended one =>
        exact ih _ (fun q h => asks q ⟨_, .refl, h⟩) (fun v h => free v ⟨_, .refl, h⟩) (sees.shorter one)
      | more one _ rest =>
        have out := one.out (ans := ⊤) fun _ _ _ _ => trivial
        exact more (ih _ (fun q h => asks q ⟨_, .refl, h⟩) (fun v h => free v ⟨_, .refl, h⟩) one)
          (rest (fun q ⟨x, reach, h⟩ => asks q ⟨x, reach.head out, h⟩)
            fun v ⟨x, reach, h⟩ => free v ⟨x, reach.head out, h⟩)
  rintro l (_ | a) run
  · obtain ⟨l', run', seen⟩ := whole asks free run
    exact ⟨l', none, run', seen, .none⟩
  · obtain ⟨a', fine, rel⟩ := sure a (run.out fun _ _ _ _ => trivial)
    obtain ⟨l', run', seen⟩ := whole asks free run [] (some a')
      (.last (.inr ⟨[], .inr a', [], ⟨rfl, fun _ e => Option.some.inj e ▸ fine⟩, ⟨rfl, by simp⟩, rfl⟩))
    exact ⟨_, _, run', by simpa using seen, .some rel⟩

variable {k : ℕ} {D : Display (Two (EN k)) Event} {𝒪 : Oracles (2 ^ k)}

theorem Sees.samples (sees : Sees D 𝒪) : SeesSamples (D.withCalls fun q => D.call (.inl q)) 𝒪.sample :=
  ⟨⟨sees.note, fun _ => sees.call _, fun q => sees.ends (.inl q)⟩, sees.sample, sees.coins⟩

theorem Sees.computes (sees : Sees D 𝒪) {α α' : Type} {t : Alg SamplingAndCoins α} {n : ℕ}
    {good : α' → Prop} {R : α → α' → Prop} (asks : t.Asks ⊤ (OnInstance n))
    (sure : t.Sure ⊤ fun a => ∃ a', good a' ∧ R a a') (free : t.Notes ⊤ Uncounted := by uncounted) :
    Refines (t.inl.Shown D) (𝒪.computes good) R := shown_subst (t := t) ▸ sees.samples.computes asks sure free

/-- The rank-two oracle is answered by the texts `h`, which the procedures `plane` allow. -/
theorem SeesSamples.answer {D sample} (sees : SeesSamples D sample)
    {h : RankTwo.Query (EN k) → Alg SamplingAndCoins (RankTwo.Answer (EN k))} {plane}
    (answers : ∀ q, Refines ((h q).Shown D) (plane (writeQuery q)) fun a y => writeAnswer q a = y) :
    ∃ D', Sees D' ⟨sample, plane⟩ ∧ ∀ {α : Type} (t : Alg (Two (EN k)) α), (t.answer h).Shown D = t.Shown D' :=
  have quiet := sees.toQuiet.withCalls (S' := Two (EN k)) fun
    | .inl q => ask q
    | .inr q => tick.bind fun _ => h q
  ⟨_, ⟨quiet, sees.sample, sees.coins, fun q => .tick_bind (k := fun _ => h q) sees.toQuiet (answers q)⟩,
    fun t => shown_subst.trans (congrArg (t.Shown <| D.withCalls ·) (funext fun | .inl _ | .inr _ => rfl))⟩

end QL.P01
