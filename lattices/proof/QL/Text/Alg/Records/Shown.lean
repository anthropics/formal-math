/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Text.Alg.Semantics.Basic
public import QLStatement.Base.Tie.Text.Loops
public import QLStatement.Base.Tie.Text.Calls

/-! # Rules for the executions that a text shows -/

public section

namespace QL

variable {S S' : Interface} {E E' α β σ : Type} {D : Display S E} {ans : AllowedAnswers S} {t : Alg S α} {l : List E}
  {a : α} {b : β}

/-- The calls show answers in `ans` only. -/
@[expose] def Display.Answers (D : Display S E) (ans : AllowedAnswers S) : Prop :=
  ∀ q l a, D.call q l (some a) → ans q a

/-- Calls and recordings may be seen before they have begun. -/
@[expose] def Display.Starts (D : Display S E) : Prop := (∀ q, D.call q [] none) ∧ ∀ v, D.note v [] none

/-- Only complete calls and recordings are seen. -/
@[expose] def Display.whole (D : Display S E) : Display S E :=
  ⟨fun q l o => ∃ a, o = some a ∧ D.call q l (some a), fun v l o => o = some () ∧ D.note v l (some ())⟩

namespace Alg

@[simp] theorem shown_pure {a' : α} : (pure a : Alg S α).Shown D l (some a') ↔ l = [] ∧ a' = a := by simp [Shown]

theorem shown_bind {k : α → Alg S β} : (t.bind k).Shown D l (some b) ↔
    ∃ l₁ a l₂, t.Shown D l₁ (some a) ∧ (k a).Shown D l₂ (some b) ∧ l = l₁ ++ l₂ := by simp [Shown]

theorem Shown.bind {k : α → Alg S β} {l' o} (h : t.Shown D l (some a)) (h' : (k a).Shown D l' o) :
    (t.bind k).Shown D (l ++ l') o := .inr ⟨_, _, _, h, h', rfl⟩

theorem shown_map {f : α → β} :
    (t.bind fun a => pure (f a)).Shown D l (some b) ↔ ∃ a, t.Shown D l (some a) ∧ b = f a := by
  rw [shown_bind]
  refine ⟨?_, fun ⟨a, h, e⟩ => ⟨l, a, [], h, shown_pure.2 ⟨rfl, e⟩, by simp⟩⟩
  rintro ⟨_, a, _, h, h', rfl⟩
  obtain ⟨rfl, rfl⟩ := shown_pure.1 h'
  exact ⟨a, by simpa using h, rfl⟩

theorem Shown.last {c : σ → Alg S (σ ⊕ α)} {s} (h : (c s).Shown D l (some (.inr a))) : (loop c s).Shown D l (some a) :=
  Behavior.Rounds.last h

theorem Shown.more {c : σ → Alg S (σ ⊕ α)} {s s' l' o} (h : (c s).Shown D l (some (.inl s')))
    (h' : (loop c s').Shown D l' o) : (loop c s).Shown D (l ++ l') o := Behavior.Rounds.more h h'

theorem shown_round {c : σ → Alg S (σ ⊕ α)} {s} :
    (loop c s).Shown D l (some a) ↔ ((c s).bind (Sum.elim (loop c) pure)).Shown D l (some a) := by
  refine ⟨fun run => ?_, fun run => ?_⟩
  · cases run with
    | last one => simpa using one.bind (k := Sum.elim (loop c) pure) (shown_pure.2 ⟨rfl, rfl⟩)
    | more one rest => exact one.bind rest
  · obtain ⟨_, _ | _, _, one, rest, rfl⟩ := shown_bind.1 run
    · exact one.more rest
    · obtain ⟨rfl, rfl⟩ := shown_pure.1 rest
      simpa using one.last

/-- Only the rounds on the members of the list matter. -/
theorem Shown.forEach_congr {v : List β} {s s' : σ} {f g : β → σ → Alg S σ} (same : ∀ x ∈ v, f x = g x)
    (h : (forEach v s f).Shown D l (some s')) : (forEach v s g).Shown D l (some s') := by
  induction v generalizing s l with
  | nil =>
    obtain ⟨_, _, _, first, rest, rfl⟩ := shown_bind.1 (shown_round.1 h)
    obtain ⟨rfl, rfl⟩ := shown_pure.1 first
    obtain ⟨rfl, rfl⟩ := shown_pure.1 rest
    exact .last (shown_pure.2 ⟨rfl, rfl⟩)
  | cons x v ih =>
    obtain ⟨_, _, _, first, rest, rfl⟩ := shown_bind.1 (shown_round.1 h)
    obtain ⟨_, one, rfl⟩ := shown_map.1 first
    exact .more (shown_map.2 ⟨_, same x (.head _) ▸ one, rfl⟩) (ih (fun y hy => same y (.tail _ hy)) rest)

theorem shown_tick {o} (h : (tick : Alg S Unit).Shown D l o) : l = [] := by
  cases h with
  | within h | last h | ended h => exact h.1
  | more h => cases h.2 _ rfl

theorem shown_subst {h : ∀ q : S'.Query, Alg S (S'.Answer q)} {t : Alg S' α} :
    (t.subst h).Shown D = t.Shown (D.withCalls fun q => (h q).Shown D) := by
  induction t with
  | pure | ask | note => rfl
  | bind t k ih ih' => funext l y; simp only [subst, Shown, ih, ih']
  | loop c s ih => funext l y; simp only [subst, Shown, ih]

theorem Shown.start (hD : D.Starts) (t : Alg S α) : t.Shown D [] none := by
  induction t with
  | pure => exact ⟨rfl, nofun⟩
  | ask q => exact hD.1 q
  | note v => exact hD.2 v
  | bind _ _ ih => exact .inl ⟨ih, rfl⟩
  | loop _ s ih => exact .within (ih s)

/-! ## Complete executions -/

/-- Induction on the rounds of a complete execution of a loop. -/
@[elab_as_elim]
theorem Shown.loop_induction {c : σ → Alg S (σ ⊕ α)} {motive : ∀ s l, (loop c s).Shown D l (some a) → Prop}
    (last : ∀ {s l} (one : (c s).Shown D l (some (.inr a))), motive s l one.last)
    (more : ∀ {s l s' l'} (one : (c s).Shown D l (some (.inl s'))) (rest : (loop c s').Shown D l' (some a)),
      motive s' l' rest → motive s (l ++ l') (one.more rest)) {s l} (run : (loop c s).Shown D l (some a)) :
    motive s l run := by
  suffices ∀ {s l o} (run : Behavior.Rounds (fun s => (c s).Shown D) s l o) (e : o = some a), motive s l (e ▸ run) from
    this run rfl
  intro s l o run e
  induction run with
  | within | ended => cases e
  | last one => cases e; exact last one
  | more one rest ih => subst e; exact more one rest (ih rfl)

/-- Induction on a complete execution. -/
@[elab_as_elim]
theorem Shown.induction {motive : ∀ {α : Type} (t : Alg S α) l a, t.Shown D l (some a) → Prop}
    (pure : ∀ {α} (a : α), motive (pure a) [] a (shown_pure.2 ⟨rfl, rfl⟩))
    (ask : ∀ {q l a} (call : D.call q l (some a)), motive (ask q) l a call)
    (note : ∀ {v l} (noted : D.note v l (some ())), motive (note v) l () noted)
    (bind : ∀ {α β} {t : Alg S α} {k : α → Alg S β} {l a l' b} (first : t.Shown D l (some a))
      (rest : (k a).Shown D l' (some b)), motive t l a first → motive (k a) l' b rest →
        motive (t.bind k) (l ++ l') b (first.bind rest))
    (last : ∀ {σ α} {c : σ → Alg S (σ ⊕ α)} {s l a} (one : (c s).Shown D l (some (.inr a))),
      motive (c s) l (.inr a) one → motive (loop c s) l a one.last)
    (more : ∀ {σ α} {c : σ → Alg S (σ ⊕ α)} {s l s' l' a} (one : (c s).Shown D l (some (.inl s')))
      (rest : (loop c s').Shown D l' (some a)), motive (c s) l (.inl s') one → motive (loop c s') l' a rest →
        motive (loop c s) (l ++ l') a (one.more rest))
    {α : Type} {t : Alg S α} {l a} (run : t.Shown D l (some a)) : motive t l a run := by
  induction t generalizing l with
  | pure =>
    obtain ⟨rfl, rfl⟩ := shown_pure.1 run
    exact pure _
  | ask => exact ask run
  | note => exact note run
  | bind t k ih ih' =>
    obtain ⟨_, x, _, first, rest, rfl⟩ := shown_bind.1 run
    exact bind first rest (ih first) (ih' x rest)
  | loop c s ih =>
    induction run using Shown.loop_induction with
    | last one => exact last one (ih _ one)
    | more one rest later => exact more one rest (ih _ one) later

/-- A loop whose rounds show what those of another loop show, from related states. -/
theorem Shown.simulate {τ : Type} {c : σ → Alg S (σ ⊕ α)} {c' : τ → Alg S (τ ⊕ β)} {R : σ → τ → Prop} {Q : α → β → Prop}
    (round : ∀ s u l y, R s u → (c s).Shown D l (some y) → ∃ z, (c' u).Shown D l (some z) ∧ Sum.LiftRel R Q y z) {s u}
    (start : R s u) (h : (loop c s).Shown D l (some a)) : ∃ b, (loop c' u).Shown D l (some b) ∧ Q a b := by
  induction h using Shown.loop_induction generalizing u with
  | last h =>
    obtain ⟨_, h, _ | hQ⟩ := round _ _ _ _ start h
    exact ⟨_, h.last, hQ⟩
  | more h _ rest =>
    obtain ⟨_, h, hR | _⟩ := round _ _ _ _ start h
    exact (rest hR).imp fun _ r => ⟨h.more r.1, r.2⟩

/-- A function that is applied to each result. -/
theorem Shown.of_collect_map {n : ℕ} {f : ℕ → Alg S α} {g : α → β} {bs}
    (h : (collect n fun j => (f j).bind fun a => pure (g a)).Shown D l (some bs)) :
    ∃ as, (collect n f).Shown D l (some as) ∧ bs = as.map g := by
  refine h.simulate (R := fun s (u : ℕ × List α) => s = (u.1, u.2.map g)) (Q := fun bs (as : List α) => bs = as.map g)
    ?_ rfl
  rintro _ ⟨j, as⟩ l y rfl h
  dsimp only at h ⊢
  split at h
  · obtain ⟨_, both, rfl⟩ := shown_map.1 h
    obtain ⟨a, one, rfl⟩ := shown_map.1 both
    exact ⟨.inl (j + 1, a :: as), by rw [ite_eq_left ‹j < n›]; exact shown_map.2 ⟨a, one, rfl⟩, .inl rfl⟩
  · obtain ⟨rfl, rfl⟩ := shown_pure.1 h
    exact ⟨.inr as.reverse, by rw [ite_eq_right ‹¬j < n›]; exact shown_pure.2 ⟨rfl, rfl⟩, .inr List.map_reverse.symm⟩

/-- The output of an execution is an output. -/
theorem Shown.out (hD : D.Answers ans) (h : t.Shown D l (some a)) : t.Out ans a := by
  induction h using Shown.induction with
  | pure | note => rfl
  | ask call => exact hD _ _ _ call
  | bind _ _ first rest => exact ⟨_, first, rest⟩
  | last _ one => exact .stop one
  | more _ _ one rest => exact one.more rest

/-- For complete executions only complete calls and recordings matter. -/
theorem Shown.whole (run : t.Shown D l (some a)) : t.Shown D.whole l (some a) := by
  induction run using Shown.induction with
  | pure => exact shown_pure.2 ⟨rfl, rfl⟩
  | ask call => exact ⟨_, rfl, call⟩
  | note noted => exact ⟨rfl, noted⟩
  | bind _ _ first rest => exact first.bind rest
  | last _ one => exact one.last
  | more _ _ one rest => exact one.more rest

/-! ## From one display to another -/

section
variable {D' : Display S E'} {o : Option α}

/-- An execution is seen in another way, call by call and record by record. -/
theorem Shown.exists_rel {R : List E → List E' → Prop} (answers : D'.Answers ans) (nil : R [] [])
    (append : ∀ {l l' m m'}, R l l' → R m m' → R (l ++ m) (l' ++ m'))
    (calls : ∀ q, t.Asked ans q → ∀ l o, D.call q l o → ∃ l', D'.call q l' o ∧ R l l')
    (notes : ∀ v l o, D.note v l o → ∃ l', D'.note v l' o ∧ R l l') (run : t.Shown D l o) :
    ∃ l', t.Shown D' l' o ∧ R l l' := by
  induction t generalizing l with
  | pure => exact ⟨[], ⟨rfl, run.2⟩, run.1 ▸ nil⟩
  | ask q => exact calls q rfl l o run
  | note v => exact notes v l o run
  | bind t k ih ih' =>
    obtain ⟨run, rfl⟩ | ⟨_, x, _, first, rest, rfl⟩ := run
    · exact (ih (fun q h => calls q (.inl h)) run).imp fun _ h => ⟨.inl ⟨h.1, rfl⟩, h.2⟩
    · obtain ⟨_, first, early⟩ := ih (fun q h => calls q (.inl h)) first
      obtain ⟨_, rest, late⟩ := ih' x (fun q h => calls q (.inr ⟨x, first.out answers, h⟩)) rest
      exact ⟨_, first.bind rest, append early late⟩
  | loop c s ih =>
    replace run : Behavior.Rounds (fun s => (c s).Shown D) s l o := run
    induction run with
    | within one => exact (ih _ (fun q h => calls q ⟨_, .refl, h⟩) one).imp fun _ h => ⟨.within h.1, h.2⟩
    | last one => exact (ih _ (fun q h => calls q ⟨_, .refl, h⟩) one).imp fun _ h => ⟨.last h.1, h.2⟩
    | ended one => exact (ih _ (fun q h => calls q ⟨_, .refl, h⟩) one).imp fun _ h => ⟨.ended h.1, h.2⟩
    | more one _ rest =>
      obtain ⟨_, one, early⟩ := ih _ (fun q h => calls q ⟨_, .refl, h⟩) one
      obtain ⟨_, rest, late⟩ := rest fun q ⟨x, reach, h⟩ => calls q ⟨x, reach.head (one.out answers), h⟩
      exact ⟨_, one.more rest, append early late⟩

/-- What holds of the events of calls and records holds of the events of an execution. -/
theorem Shown.forall_mem {good : E → Prop} (answers : D.Answers ans)
    (calls : ∀ q, t.Asked ans q → ∀ l o, D.call q l o → ∀ e ∈ l, good e)
    (notes : ∀ v l o, D.note v l o → ∀ e ∈ l, good e) (run : t.Shown D l o) : ∀ e ∈ l, good e :=
  have ⟨_, _, all⟩ := run.exists_rel (R := fun l _ => ∀ e ∈ l, good e) answers nofun
    (fun early late => List.forall_mem_append.2 ⟨early, late⟩)
    (fun q asked l o call => ⟨l, call, calls q asked l o call⟩) fun v l o noted => ⟨l, noted, notes v l o noted⟩
  all

/-- The events of an execution are replaced by related ones. -/
theorem Shown.forall₂ {r : E → E' → Prop} {l'} (answers : D'.Answers ans)
    (calls : ∀ q, t.Asked ans q → ∀ l l' o, List.Forall₂ r l l' → D.call q l o → D'.call q l' o)
    (notes : ∀ v l l' o, List.Forall₂ r l l' → D.note v l o → D'.note v l' o) (related : List.Forall₂ r l l')
    (run : t.Shown D l o) : t.Shown D' l' o := by
  have split {l₁ l₂ l'} (h : List.Forall₂ r (l₁ ++ l₂) l') :
      ∃ l₁' l₂', List.Forall₂ r l₁ l₁' ∧ List.Forall₂ r l₂ l₂' ∧ l' = l₁' ++ l₂' :=
    ⟨_, _, by simpa using List.forall₂_take l₁.length h, by simpa using List.forall₂_drop l₁.length h,
      (List.take_append_drop ..).symm⟩
  induction t generalizing l l' with
  | pure => exact ⟨List.forall₂_nil_left_iff.1 (run.1 ▸ related), run.2⟩
  | ask q => exact calls q rfl l l' o related run
  | note v => exact notes v l l' o related run
  | bind t k ih ih' =>
    obtain ⟨run, rfl⟩ | ⟨_, x, _, first, rest, rfl⟩ := run
    · exact .inl ⟨ih (fun q h => calls q (.inl h)) related run, rfl⟩
    · obtain ⟨_, _, early, late, rfl⟩ := split related
      have first := ih (fun q h => calls q (.inl h)) early first
      exact first.bind (ih' x (fun q h => calls q (.inr ⟨x, first.out answers, h⟩)) late rest)
  | loop c s ih =>
    replace run : Behavior.Rounds (fun s => (c s).Shown D) s l o := run
    induction run generalizing l' with
    | within one => exact .within (ih _ (fun q h => calls q ⟨_, .refl, h⟩) related one)
    | last one => exact .last (ih _ (fun q h => calls q ⟨_, .refl, h⟩) related one)
    | ended one => exact .ended (ih _ (fun q h => calls q ⟨_, .refl, h⟩) related one)
    | more one _ rest =>
      obtain ⟨_, _, early, late, rfl⟩ := split related
      have one := ih _ (fun q h => calls q ⟨_, .refl, h⟩) early one
      exact one.more (rest (fun q ⟨x, reach, h⟩ => calls q ⟨x, reach.head (one.out answers), h⟩) late)

/-- The events, all of them `good`, are renamed. -/
theorem Shown.rename {φ : E → E'} {good : E → Prop} (answers : D'.Answers ans)
    (calls : ∀ q, t.Asked ans q → ∀ l o, (∀ e ∈ l, good e) → D.call q l o → D'.call q (l.map φ) o)
    (notes : ∀ v l o, D.note v l o → D'.note v (l.map φ) o) (all : ∀ e ∈ l, good e) (run : t.Shown D l o) :
    t.Shown D' (l.map φ) o := by
  have renamed {l l'} : List.Forall₂ (fun e e' => good e ∧ e' = φ e) l l' ↔ (∀ e ∈ l, good e) ∧ l' = l.map φ := by
    induction l generalizing l' <;> cases l' <;> simp_all [and_assoc, and_left_comm]
  refine run.forall₂ answers (fun q asked l l' o related => ?_) (fun v l l' o related => ?_) (renamed.2 ⟨all, rfl⟩)
  all_goals obtain ⟨all, rfl⟩ := renamed.1 related
  exacts [calls q asked l o all, notes v l o]

/-- The same for a complete execution. -/
theorem Shown.image {φ : E → E'} {good : E → Prop}
    (calls : ∀ q l y, (∀ e ∈ l, good e) → D.call q l (some y) → D'.call q (l.map φ) (some y))
    (notes : ∀ v l y, D.note v l y → D'.note v (l.map φ) y) {y} (all : ∀ e ∈ l, good e)
    (run : t.Shown D l (some y)) : t.Shown D' (l.map φ) (some y) := by
  refine run.whole.rename (ans := ⊤) (fun _ _ _ _ => trivial) ?_ ?_ all
  · rintro q - l _ all ⟨y, rfl, call⟩
    exact calls q l y all call
  · rintro v l _ ⟨rfl, noted⟩
    exact notes v l _ noted

end

variable {D' : Display S E} {o : Option α}

/-- A display that shows more of the calls that `t` makes, if all events are `good`. -/
theorem Shown.mono_on {good : E → Prop} (notes : ∀ v l o, D.note v l o → D'.note v l o)
    (calls : ∀ q, t.Asked ⊤ q → ∀ l o, (∀ e ∈ l, good e) → D.call q l o → D'.call q l o) (all : ∀ e ∈ l, good e)
    (run : t.Shown D l o) : t.Shown D' l o := by
  simpa using run.rename (φ := id) (ans := ⊤) (fun _ _ _ _ => trivial) (by simpa using calls) (by simpa using notes) all

/-- A display that shows more. -/
theorem Shown.mono (calls : ∀ q l o, D.call q l o → D'.call q l o)
    (notes : ∀ v l o, D.note v l o → D'.note v l o) (run : t.Shown D l o) : t.Shown D' l o :=
  run.mono_on (good := ⊤) notes (fun q _ l o _ => calls q l o) fun _ _ => trivial

theorem Shown.mono_some (calls : ∀ q l a, D.call q l (some a) → D'.call q l (some a))
    (notes : D.note = D'.note) (run : t.Shown D l (some a)) : t.Shown D' l (some a) := by
  simpa using run.image (φ := id) (good := ⊤) (by simpa using calls) (by simp [notes]) fun _ _ => trivial

variable {D' : Display S' E} {h : ∀ q : S'.Query, Alg S (S'.Answer q)} {u : Alg S' α}

/-- The calls of `u` are carried out by `h`: what these show is what `D'` shows of the calls. -/
theorem Shown.of_subst {ans' : AllowedAnswers S'} (notes : D.note = D'.note) (answers : D'.Answers ans')
    (calls : ∀ q, u.Asked ans' q → ∀ l o, (h q).Shown D l o → D'.call q l o) (run : (u.subst h).Shown D l o) :
    u.Shown D' l o := by
  simpa using (shown_subst ▸ run :).rename (φ := id) (good := ⊤) answers
    (by simpa [Display.withCalls] using calls) (by simp [Display.withCalls, notes]) fun _ _ => trivial

/-- The same for complete executions. -/
theorem Shown.of_subst_some {ans : AllowedAnswers S'} {g : ∀ q : S'.Query, Alg S (S'.Answer q)}
    (notes : D.note = D'.note) (answers : D'.Answers ans)
    (calls : ∀ q, u.Asked ans q → ∀ l x, (g q).Shown D l (some x) → D'.call q l (some x))
    (run : (u.subst g).Shown D l (some a)) : u.Shown D' l (some a) :=
  let whole : Display S' E := ⟨fun q l o => ∀ x ∈ o, D'.call q l (some x), D'.note⟩
  have run : u.Shown whole l (some a) := run.of_subst notes (fun q l x call => answers q l x (call x rfl))
    (by rintro q asked l _ run x rfl; exact calls q asked l x run)
  run.mono_some (D := whole) (fun _ _ x call => call x rfl) rfl

/-- Conversely, what `D'` shows of the calls is shown by the texts that carry them out. -/
theorem Shown.subst (notes : D.note = D'.note) (calls : ∀ q l o, D'.call q l o → (h q).Shown D l o)
    (run : u.Shown D' l o) : (u.subst h).Shown D l o :=
  shown_subst ▸ run.mono calls fun _ _ _ noted => (notes ▸ noted : D.note ..)

end Alg

end QL
