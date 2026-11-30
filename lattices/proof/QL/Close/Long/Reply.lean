/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Long.Basic
public import QL.Machine.Compose.Prefaces
import QL.Machine.Recorded.TraceSide
import QL.Machine.Recorded.Alike
import QL.Data.Basic.Prefix
import Crypto.Machine.Paths

/-! # One call of a given program: its answer, and the exchanges of its run -/

public section

namespace QL

open Alg Tape Crypto
open Machine (exchanges louder Rec eventsOf notes)

variable {Ω α β γ : Type} {ar : Arity Ω Empty}

/-! ## Behaviors that depend on the events only -/

private theorem parts {l₁ l₂ l' : List (Sight ar)} (e : l'.map (·.1) = (l₁ ++ l₂).map (·.1)) :
    ∃ k₁ k₂, l' = k₁ ++ k₂ ∧ k₁.map (·.1) = l₁.map (·.1) ∧ k₂.map (·.1) = l₂.map (·.1) :=
  List.map_eq_append_iff.1 (e.trans List.map_append)

/-- The events decide whether `B` holds. -/
@[expose] def Behavior.ByEvents (B : Behavior (Sight ar) β) : Prop :=
  ∀ l l' o, B l o → l'.map (·.1) = l.map (·.1) → B l' o

theorem Behavior.ByEvents.once {R : β → List (Sight ar) → Prop}
    (h : ∀ y l l', R y l → l'.map (·.1) = l.map (·.1) → R y l') : (Behavior.once R).framed.ByEvents := by
  rintro _ _ _ ⟨first, words, rfl, idle, seen⟩ e
  obtain ⟨k₁, k₂, rfl, e₁, e₂⟩ := parts e
  refine ⟨k₁, k₂, rfl, fun s hs => ?_, seen.imp (.imp_left fun none => ?_) (.imp fun y => .imp_left (h y _ _ · e₂))⟩
  · obtain ⟨s', hs', same⟩ := exists_of_map_eq e₁ hs
    exact same ▸ idle s' hs'
  · simpa [none] using e₂

/-- If the events decide for the calls, they decide for the text. -/
theorem Behavior.ByEvents.shown {S : Interface} {t : Alg S β} {B : ∀ q, Behavior (Sight ar) (S.Answer q)}
    (calls : ∀ q, (B q).ByEvents) : (t.Shown (Display.plain.withCalls B)).ByEvents := by
  have same {l l' : List (Sight ar)} : List.Forall₂ (fun s s' => s'.1 = s.1) l l' ↔ l'.map (·.1) = l.map (·.1) := by
    rw [eq_comm, ← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    simp only [eq_comm]
  exact fun l l' o run e => run.forall₂ (ans := ⊤) (fun _ _ _ _ => trivial)
    (fun q _ _ _ _ e call => calls q _ _ _ call (same.1 e))
    (fun v _ _ _ e noted => once (fun _ _ _ noted e => e.trans noted) _ _ _ noted (same.1 e)) (same.2 e)

/-- Of a call, exchanges are seen that are related to the answer by `seen`. -/
@[expose] def Tape.exchanged (seen : β → Transcript ar → Prop) : Behavior (Sight ar) β :=
  .once fun y l => ∃ es, seen y es ∧ l.map (·.1) = es.map .call

theorem Tape.exchanged_spec {seen : β → Transcript ar → Prop} {l y} (h : (exchanged seen).framed l (some y)) :
    seen y (exchanges (l.map (·.1))) := by
  obtain ⟨first, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, ⟨es, related, events⟩, same⟩⟩ := h
  rw [Machine.exchanges_idle_append idle, events, same y rfl]
  simpa [exchanges, List.filterMap_map, Function.comp_def] using related

/-! ## The call -/

variable [Enc α] [Enc β] {A : Prog Ω Empty} {q : α × UnaryNumber} {T S N : ℕ} {ok : β → Prop}
  {seen : β → Transcript ar → Prop}

variable (ar) in
/-- As a guest, `A` answers the call `q` in time `T` and space `S`; `ok` holds of the answer and the exchanges. -/
@[expose] def Tape.Reply (A : Prog Ω Empty) (q : α × UnaryNumber) (T S : ℕ) (ok : β → Transcript ar → Prop) : Prop :=
  ∃ t, Returns A ar.qsig (wordsOf q.1) (progCall true q).2.1 t T (S + (wordsOf q.1).length) ∧
    t.All fun es ws => ∃ y, ok y (Comp.Trace.exchanges es) ∧ true :: bitsOf y <+: unpack ws

theorem Tape.Reply.fetched (h : Reply ar A q T S fun y es => ok y ∧ seen y es) (le : T ≤ N) :
    Fetched (given A ar.qsig N S (fun _ => .done []) False) T true q ok fun y es => seen y (Comp.Trace.exchanges es) :=
  have ⟨_, returns, answers⟩ := h
  returns.fetched le answers

/-- The words `l` are the records of the run of `A` on `x` that gives `y`. -/
@[expose] def Tape.Noted [Enc γ] (A : Prog Empty Empty) (x : α) (y : γ) (l : List Crypto.Word) : Prop :=
  ∀ B, BehavesOn ⊤ A x B → ∃ s : List (Sight .empty), s.map (·.1) = l.map .note ∧ B s (some y)

/-- A program that is made to call the recorder hands out its records. -/
theorem DeterministicTime.reply_louder [Enc.Injective β] {A : Prog Empty Empty}
    (h : DeterministicTime A q.1 T (space := S) fun y => ok y ∧ bitSize y < 64 * q.2.n) {P : Prog (Adjoin Ω) Empty}
    (same : P = (louder A).mapNames (Option.map Empty.elim) id) : Reply (recording ar) P q (2 * T) S
      fun y es => ok y ∧ ∃ l, Noted A q.1 y l ∧ es = l.map (⟨none, ·, (0 : BitVec 0)⟩) := by
  obtain ⟨N, out, all⟩ := TimeWithOracles.exists_out h
  have loud := Machine.all_tree_louder all
  have returns := returns_treeOn_louder (n := (progCall true q).2.1) h.1 (all.mono fun _ _ h => h.2.2)
  obtain ⟨l, r, tree⟩ := Machine.exists_eq_notes ((Machine.classical_louder h.1).tree N) loud.total
  obtain ⟨p, path, events⟩ := Machine.exists_path_notes (ar := .empty) (l := l)
  replace path := tree ▸ ITree.path_map.2 ⟨_, path, rfl⟩
  obtain ⟨r₀, ⟨store, -⟩, ⟨allowed, short⟩, spelt, -⟩ := loud.path path
  have shows : Shows r.1.mem (r.1.aregs 0) (true :: bitsOf (out r₀)) := store ▸ shows_of_says spelt
  have runs := returns.runs.mapNames (Machine.recorder ar)
  rw [treeOn, tree, Comp.mapNames_map, Comp.mapNames_map, Machine.mapNames_notes] at runs
  rw [ITree.map_map] at runs
  refine ⟨_, same ▸ ⟨(Prog.classical_mapNames ..).2 returns.plain, runs⟩, ITree.all_map.2
    (Machine.all_notes.mono fun _ _ seen => ⟨_, ⟨allowed, l, fun B ⟨_, follows⟩ => ?_, seen⟩,
      shows.prefix_unpack (lt_words short true)⟩)⟩
  obtain ⟨s, y, seen, shown, spelt'⟩ := follows.of_path h.1 (ITree.path_map.2 ⟨r, path, rfl⟩) fun _ _ => trivial
  exact ⟨s, seen.trans events, (shows_of_says spelt').unique shows ▸ shown⟩

end QL
