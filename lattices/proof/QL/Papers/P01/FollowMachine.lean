/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Papers.P01.Follow
import QL.Machine.Recorded.TraceSide

/-! # A program that executes a text carries out the procedures that the text follows -/

public section

namespace QL.P01

open Crypto Alg Common Common.Letter Machine Procedure ModuleLattices

section Letters

variable {I γ : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] {L : OracleClass I O}

/-- The events of a log, the first one first. -/
private noncomputable def shownOf (log : Log) : List Event := (log.map .ofCall).reverse

/-- A letter shows one bit. -/
private def letters : Display sig Event :=
  ⟨Sum.rec (fun _ l _ => l = []) fun c => .once fun y l => l = [c.elim (.fetched y.join) .sent], lineSeen⟩

private theorem isBit_ofCall (e) : (Event.ofCall e).isBit := by
  unfold Event.ofCall
  cases bit e.1 <;> rfl

private theorem Shows.append {t t' l l'} (h : Shows t l) (h' : Shows t' l') : Shows (t ++ t') (l ++ l') := by
  induction h with
  | nil => exact h'
  | coin _ ih => exact .coin ih
  | bit _ ih => exact .bit ih
  | line at_line _ ih => exact List.append_assoc .. ▸ .line at_line ih
  | other none _ ih => exact List.append_assoc .. ▸ .other none ih

/-- The bits among the events are those of the log. -/
private theorem Shows.bits {t l} (h : Shows t l) :
    l.filter Event.isBit = shownOf (Transcript.base (ar := Arity.empty.adjoin _) t.base.reverse).log := by
  have silent (v) (t : Transcript _) : Transcript.base (recordOf v ++ t) = t.base := by
    simp [recordOf, Transcript.base, List.filterMap_map]
  induction h with
  | nil => rfl
  | coin _ ih => simpa [Transcript.base, Transcript.log] using ih
  | bit _ ih => simpa [Transcript.base, Transcript.log, shownOf, isBit_ofCall] using ih
  | @line e _ _ _ at_line _ ih =>
    rw [silent, ← ih, List.filter_cons_of_neg (by cases e <;> first | exact at_line.elim | simp [Event.isBit])]
  | other _ _ ih => rw [silent, ih]

private theorem heard_idle {first l : List (Sight (oracleAndCoin (64 * 1)))} (idle : Idle first) :
    heard ((first ++ l).map (·.1)) = heard (l.map (·.1)) := by
  rw [List.map_append, heard, List.filterMap_append, List.filterMap_eq_nil_iff.2, List.nil_append, heard]
  exact List.forall_mem_map.2 fun e he => by obtain ⟨_, _, h | h⟩ := idle e he <;> rw [h]

private theorem shown_letters {t : Alg sig γ} {l o} (run : t.Shown (askDisplay (fun _ => 32) (64 * 1)) l o) :
    ∃ l', t.Shown letters l' o ∧ Shows (heard (l.map (·.1))) l' := by
  refine run.exists_rel (D' := letters) (ans := ⊤) (R := fun l l' => Shows (heard (l.map (·.1))) l')
    (fun _ _ _ _ => trivial) .nil (fun early late => ?_) ?_ ?_
  · simpa only [List.map_append, heard, List.filterMap_append] using early.append late
  · rintro (n | c) - _ o call
    · obtain ⟨first, l, rfl, idle, xs, events, -⟩ := call
      refine ⟨[], rfl, ?_⟩
      rw [heard_idle idle, events]
      clear events
      induction xs with
      | nil => exact .nil
      | cons x xs ih => exact .coin ih
    obtain ⟨first, l, rfl, idle, ⟨rfl, rfl⟩ | ⟨y, ⟨q, a, asked, ⟨-, answer⟩, events⟩, same⟩⟩ := call <;>
      rw [heard_idle idle]
    · exact ⟨[], .inl ⟨rfl, rfl⟩, .nil⟩
    have sent : bit q = c := asked.2 ▸ bit_word c
    exact ⟨_, .inr ⟨y, rfl, same⟩, by rw [events, ← bit_of_heard answer, ← sent]; exact .bit .nil⟩
  · rintro v _ o ⟨first, l, rfl, idle, ⟨rfl, rfl⟩ | ⟨_, events, same⟩⟩ <;> rw [heard_idle idle]
    · exact ⟨[], .inl ⟨rfl, rfl⟩, .nil⟩
    have record : heard (l.map (·.1)) = recordOf v ++ [] := by
      rw [events]
      simp [heard, recordOf, List.filterMap_map]
    by_cases some : ∃ e : Event, e.IsLine v
    · obtain ⟨e, at_line⟩ := some
      exact ⟨[e], .inr ⟨_, .inl ⟨e, at_line, rfl⟩, same⟩, record ▸ .line at_line .nil⟩
    · exact ⟨[], .inr ⟨_, .inr ⟨not_exists.1 some, rfl⟩, same⟩, record ▸ .other (not_exists.1 some) .nil⟩

/-- The bits of a query and of an answer. -/
private def message (query answer : List Bool) : List Event :=
  query.map .sent ++ answer.map (.fetched ∘ some) ++ [.fetched none]

/-- Queries and answers are seen bit by bit; the answers are in `ans`. -/
private def messages (ans : ∀ q, Option (O q) → Prop) : Display (Ask I O) Event :=
  ⟨Sum.rec (fun _ l _ => l = []) fun q l o => ∃ answer, l <+: message (bitsOf q) answer ∧
    ∀ a ∈ o, l = message (bitsOf q) answer ∧ a = Letter.read answer ∧ ans q a, lineSeen⟩

private theorem quiet_messages {ans} : Quiet (messages (O := O) ans) :=
  ⟨rfl, Sum.rec (fun _ => rfl) fun _ => ⟨[], List.nil_prefix, nofun⟩,
    Sum.rec (fun _ _ _ => id) fun _ _ _ ⟨answer, begins, _⟩ => ⟨answer, begins, nofun⟩⟩

private theorem shown_send (s : List Bool) {l o}
    (run : (forEach s () fun b _ => (query (some b)).bind fun _ => .pure ()).Shown letters l o) :
    l <+: s.map .sent ∧ (o ≠ none → l = s.map .sent) := by
  have one {b : Bool} {l o} (run : ((query (some b) : Alg sig _).bind fun _ => .pure ()).Shown letters l o) :
      l <+: [.sent b] ∧ (o ≠ none → l = [.sent b]) := by
    obtain ⟨⟨rfl, -⟩ | ⟨_, rfl, -⟩, rfl⟩ | ⟨_, _, _, ⟨-, ⟨⟩⟩ | ⟨_, rfl, -⟩, ⟨rfl, -⟩, rfl⟩ := run <;> simp
  induction s generalizing l with
  | nil =>
    cases run with
    | within run | ended run | last run => simp [run.1]
    | more run => cases run.2 _ rfl
  | cons b s ih =>
    cases run with
    | within run =>
      obtain ⟨run, -⟩ | ⟨_, _, _, run, ⟨rfl, -⟩, rfl⟩ := run
      all_goals exact ⟨by simpa using (one run).1.trans (List.prefix_append _ _), absurd rfl⟩
    | ended run | last run => obtain ⟨_, -, ⟨⟩⟩ := shown_map.1 run
    | more run rest =>
      obtain ⟨_, first, ⟨⟩⟩ := shown_map.1 run
      simpa [(one first).2 nofun] using ih rest

omit [Enc I] in
private theorem shown_fetch {q : I} {got : List Bool} {l o} (run : (Alg.loop (fun l => (query none).bind fun o =>
      .pure (o.join.elim (.inr (read l)) fun b => .inl (l ++ [b]))) got : Alg sig (Option (O q))).Shown letters l o) :
    ∃ rest, l <+: message [] rest ∧ ∀ a ∈ o, l = message [] rest ∧ a = Letter.read (got ++ rest) := by
  have heard (c : Option Bool) : ∃ rest, [.fetched c] <+: message [] rest := ⟨c.toList, by cases c <;> simp [message]⟩
  replace run : Behavior.Rounds _ got l o := run
  induction run with
  | within run =>
    obtain ⟨⟨rfl, -⟩ | ⟨y, rfl, -⟩, -⟩ | ⟨_, _, _, ⟨-, ⟨⟩⟩ | ⟨y, rfl, -⟩, ⟨rfl, -⟩, rfl⟩ := run
    exacts [⟨[], List.nil_prefix, nofun⟩, (heard _).imp fun _ h => ⟨h, nofun⟩, (heard _).imp fun _ h => ⟨h, nofun⟩]
  | ended run =>
    obtain ⟨_, ⟨-, ⟨⟩⟩ | ⟨y, rfl, -⟩, -⟩ := shown_map.1 run
    exact (heard _).imp fun _ h => ⟨h, nofun⟩
  | last run =>
    obtain ⟨z, ⟨-, ⟨⟩⟩ | ⟨y, rfl, same⟩, value⟩ := shown_map.1 run
    obtain rfl := same _ rfl
    cases e : z.join <;> simp only [e, Option.elim] at value ⊢ <;> cases value
    exact ⟨[], by simp [message], by simp [message]⟩
  | more run _ ih =>
    obtain ⟨z, ⟨-, ⟨⟩⟩ | ⟨y, rfl, same⟩, value⟩ := shown_map.1 run
    obtain rfl := same _ rfl
    obtain e | ⟨b, e⟩ := Option.eq_none_or_eq_some z.join <;> simp only [e, Option.elim] at value ⊢ <;> cases value
    obtain ⟨rest, begins, whole⟩ := ih
    exact ⟨b :: rest, by simpa [message] using begins, by simpa [message] using whole⟩

private theorem shown_messages {t : Alg (Ask I O) γ} {l o} (run : (t.subst chat).Shown letters l o) :
    t.Shown (messages ⊤) l o := by
  refine run.of_subst (D := letters) (ans' := ⊤) rfl (fun _ _ _ _ => trivial) ?_
  rintro (n | q) - l o run
  · exact run
  obtain ⟨run, rfl⟩ | ⟨_, _, _, run, run', rfl⟩ := run
  · exact ⟨[], (shown_send _ run).1.trans (by simp [message]), nofun⟩
  · obtain ⟨rest, begins, whole⟩ := shown_fetch run'
    rw [(shown_send _ run).2 nofun]
    exact ⟨rest, by simpa [message] using begins, fun a e => by simpa [message] using whole a e⟩

/-- `pending`, read from the events. -/
private def waiting : List Event → List Bool × List Bool := List.foldl (init := ([], [])) fun
  | p, .sent b => (p.1 ++ [b], [])
  | p, .fetched (some b) => (p.1, p.2 ++ [b])
  | _, .fetched none => ([], [])
  | p, _ => p

private theorem waiting_filter (l : List Event) : waiting (l.filter Event.isBit) = waiting l := by
  rw [waiting, List.foldl_filter]
  congr
  funext p e
  rcases e with _ | (_ | _) | _ | _ | _ | _ | _ <;> rfl

private theorem waiting_shownOf (log : Log) : waiting (shownOf log) = pending log := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    rw [pending, ← ih]
    cases first : bit e.1 <;> cases second : bit e.2 <;> simp [waiting, shownOf, Event.ofCall, first, second]

private theorem waiting_message (s a : List Bool) : waiting (s.map .sent ++ a.map (.fetched ∘ some)) = (s, a) := by
  induction a using List.reverseRecOn with
  | append_singleton a b ih => simpa [waiting, ← List.append_assoc] using congrArg (fun p => (p.1, p.2 ++ [b])) ih
  | nil =>
    induction s using List.reverseRecOn with
    | nil => rfl
    | append_singleton s b ih => simpa [waiting] using congrArg (fun p => (p.1 ++ [b], ([] : List Bool))) ih

variable (L) in
/-- The answers that have ended are possible. -/
private def Fit (l : List Event) : Prop := ∀ u q, u ++ [.fetched none] <+: l → (waiting u).1 = bitsOf q →
  possible L (.inr q) (read (waiting u).2)

private theorem fit_shownOf {u} {log : Log} (kept : AnswersFit L u log) : Fit L (shownOf log) := by
  rintro v q ⟨rest, e⟩ asked
  rw [shownOf, eq_comm, List.reverse_eq_iff, List.reverse_append, List.reverse_append, List.map_eq_append_iff] at e
  obtain ⟨_, _, rfl, -, e⟩ := e
  obtain ⟨c, earlier, rfl, last, e⟩ := List.map_eq_cons_iff.1 e
  obtain rfl : v = shownOf earlier := by simp [shownOf, e]
  rw [waiting_shownOf] at asked ⊢
  have ⟨fetches, ends⟩ : bit c.1 = none ∧ bit c.2 = none := by
    revert last
    cases first : bit c.1 <;> simp [Event.ofCall, first]
  have answer := kept c earlier q (List.suffix_append ..) fetches asked
  rwa [ends] at answer

private theorem Fit.of_filter {l : List Event} (fit : Fit L (l.filter Event.isBit)) : Fit L l := fun u q begins =>
  waiting_filter u ▸ fit _ q (List.filter_append .. ▸ begins.filter Event.isBit :)

private theorem shown_possible {t : Alg (Ask I O) γ} {l o} (fit : Fit L l) (run : t.Shown (messages ⊤) l o) :
    t.Shown (messages fun q => possible L (.inr q)) l o ∧ (o ≠ none → waiting l = ([], [])) := by
  have split {l l'} (fit : Fit L (l ++ l')) : Fit L l ∧ (waiting l = ([], []) →
      Fit L l' ∧ waiting (l ++ l') = waiting l') := by
    refine ⟨fun u q begins => fit u q (begins.trans (List.prefix_append ..)), fun rest => ?_⟩
    have later (u) : waiting (l ++ u) = waiting u := by rw [waiting, List.foldl_append, ← waiting, rest]; rfl
    exact ⟨fun u q begins => later u ▸ fit _ q (by simpa using begins), later _⟩
  induction t generalizing l with
  | pure => exact ⟨run, fun _ => run.1 ▸ rfl⟩
  | note =>
    refine ⟨run, fun _ => ?_⟩
    obtain ⟨rfl, -⟩ | ⟨_, ⟨e, at_line, rfl⟩ | ⟨-, rfl⟩, -⟩ := run
    exacts [rfl, by cases e <;> first | rfl | exact at_line.elim, rfl]
  | ask q =>
    obtain n | q := q
    · exact ⟨run, fun _ => (show l = [] from run) ▸ rfl⟩
    obtain ⟨answer, begins, whole⟩ := run
    refine ⟨⟨answer, begins, fun a e => ?_⟩, fun ne => ?_⟩
    · obtain ⟨rfl, rfl, -⟩ := whole a e
      exact ⟨rfl, rfl, by simpa [waiting_message] using fit _ q List.prefix_rfl⟩
    · obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.1 ne
      simp [(whole a rfl).1, message, waiting]
  | bind t k ih ih' =>
    obtain ⟨run, rfl⟩ | ⟨_, a, _, run, run', rfl⟩ := run
    · exact ⟨.inl ⟨(ih fit run).1, rfl⟩, absurd rfl⟩
    · obtain ⟨first, rest⟩ := ih (split fit).1 run
      obtain ⟨fit', same⟩ := (split fit).2 (rest nofun)
      exact same ▸ (ih' a fit' run').imp_left first.bind
  | loop c s ih =>
    replace run : Behavior.Rounds (fun s => (c s).Shown (messages ⊤)) s l o := run
    induction run with
    | within one => exact ⟨.within (ih _ fit one).1, absurd rfl⟩
    | last one => exact ⟨.last (ih _ fit one).1, fun _ => (ih _ fit one).2 nofun⟩
    | ended one => exact ⟨.ended (ih _ fit one).1, absurd rfl⟩
    | more one _ later =>
      obtain ⟨first, rest⟩ := ih _ (split fit).1 one
      obtain ⟨fit', same⟩ := (split fit).2 (rest nofun)
      exact same ▸ (later fit').imp_left first.more

variable {I' α α' γ' : Type} {O' : I' → Type} [Enc I'] [∀ q, Enc (O' q)] [Enc α] [Enc α'] [Enc γ] [Enc γ']

private theorem carriesOut_of {F} {x : α} {x' : α'} {t : Alg (Ask I O) γ} {L' : OracleClass I' O'} {p : Procedure γ'}
    {w : ℕ} (classical : F.classical) (executes : ByLetters F x L t) (begun : BegunByLetters F x L t)
    (input : enc x = enc x') (kept : ∀ u (log : Log), AnswersFit L' (fun _ => u) log → AnswersFit L (fun _ => u) log)
    (short : t.Sure (possible L) (bitSize · < w))
    (follows : Refines (t.Shown (messages fun q => possible L (.inr q))) p fun y y' => enc y' = enc y) :
    CarriesOut F x' L' p := by
  have words : wordsOf x' = wordsOf x := congrArg (fun v : BinaryTree => wordsOf v) input.symm
  have seen {l o u} (shown : (t.subst chat).Shown lettersSeen l o)
      (fit : AnswersFit L (fun _ => u) (logOf (l.map (·.1)))) :
      ∃ l' o', p l' o' ∧ Shows (heard (l.map (·.1))) (l'.filter Event.isShown) ∧
        l'.filter Event.isBit = shownOf (logOf (l.map (·.1))) ∧
        ∀ y ∈ o, bitSize y < w ∧ ∃ y' ∈ o', enc y' = enc y := by
    obtain ⟨_, spoken, shows⟩ := shown_letters shown
    have bits := shows.bits
    rw [base_heard] at bits
    have run := (shown_possible (.of_filter (bits ▸ fit_shownOf fit)) (shown_messages spoken)).1
    obtain ⟨l', o', carried, rfl, rel⟩ := follows _ _ run
    refine ⟨l', o', carried, shows, .trans ?_ bits, ?_⟩
    · rw [List.filter_filter]
      exact List.filter_congr fun e _ => by cases e <;> rfl
    · rintro y rfl
      cases rel
      exact ⟨short y (run.out (Sum.rec (fun _ _ _ _ => trivial) fun _ _ a ⟨_, _, whole⟩ => (whole a rfl).2.2)),
        _, rfl, ‹_›⟩
  rw [CarriesOut, words]
  refine ⟨⟨w, fun 𝒪 T m r run ⟨u, fit⟩ => ?_⟩, fun m => ?_⟩
  · replace fit := kept u _ fit
    by_cases halted : r.halted
    · obtain ⟨l, y, shown, spelt, -, log⟩ :=
        executes.shown (fun _ => le_rfl) run (weight_ne_zero classical run halted) fit
      obtain ⟨l', _, carried, -, same, out⟩ := seen shown (log ▸ fit)
      obtain ⟨brief, y', rfl, code⟩ := out y rfl
      refine ⟨l', _, carried, log ▸ same, fun _ => ⟨_, rfl, ?_⟩⟩
      simpa only [bitSize, Says, bitsOf, code] using And.intro brief spelt
    · obtain ⟨r', run', -, side, -⟩ := Tape.exists_reread 0 run
      obtain ⟨l, shown, events⟩ := begun 𝒪 T r' run' ⟨u, side ▸ fit⟩
      have log : logOf (l.map (·.1)) = r.side.base.log := by rw [logOf, events, side, List.reverse_reverse]
      obtain ⟨l', o', carried, -, same, -⟩ := seen shown (log ▸ fit)
      exact ⟨l', o', carried, log ▸ same, fun h => absurd h halted⟩
  · obtain ⟨voiced, voices, all⟩ := executes m
    refine ⟨voiced, voices, fun 𝒪 T r run weight ⟨u, fit⟩ => ?_⟩
    obtain ⟨es, occurs, side⟩ := occurs_of_voiced run weight
    obtain ⟨l, last, _, e, idle, behaves, spelt⟩ := all 𝒪 _ es occurs
    have events : heard (l.map (·.1)) = r.side.reverse := by
      rw [← side, ← map_fst_annotate _ es, e, List.map_append, heard, heard, List.filterMap_append, eq_comm,
        List.append_right_eq_self]
      exact (congrArg (heard <| ·.map (·.1)) last.append_nil).symm.trans (heard_idle idle)
    have log : logOf (l.map (·.1)) = r.side.base.base.log := by
      rw [logOf, ← base_heard, events]
      simp [Transcript.base]
    obtain ⟨y, ⟨⟩, shown⟩ | ⟨-, never⟩ := behaves
    · obtain ⟨l', _, carried, shows, -, out⟩ := seen shown (log ▸ kept u _ fit)
      obtain ⟨-, y', rfl, code⟩ := out y rfl
      refine ⟨l', y', carried, events ▸ shows, ?_⟩
      simpa only [bitSize, Says, bitsOf, code] using spelt y rfl
    · exact (never u (log ▸ kept u _ fit :)).elim

/-- A query whose answers can be read is a call. -/
private theorem refines_call {β β' : Type} [Enc β'] {q : I} {q' : I'} {f : Option (O q) → β} {R : β → β' → Prop}
    (same : enc q' = enc q)
    (answers : ∀ o, possible L (.inr q) o → ∃ a a', o = some a ∧ enc a' = enc a ∧ R (f o) a') :
    Refines (((query q).bind fun o => .pure (f o)).Shown (messages fun q => possible L (.inr q))) (call q') R := by
  refine Refines.bind_plain (R := fun o a' => R (f o) a') quiet_messages ?_ fun _ _ rel => ⟨_, .pure, rel⟩
  rintro l o ⟨answer, begins, whole⟩
  have string : bitsOf q' = bitsOf q := by simp only [bitsOf, same]
  have seen : l.filter Event.isShown = l := List.filter_eq_self.2 fun e mem => by
    have bit := (Keeps.call (α := β') q' l none ⟨answer, string ▸ begins, nofun⟩).1 e mem
    cases e <;> first | rfl | cases bit
  obtain _ | o := o
  · exact ⟨l, none, ⟨answer, string ▸ begins, nofun⟩, seen, .none⟩
  obtain ⟨all, spelt, fine⟩ := whole o rfl
  obtain ⟨a, a', rfl, code, rel⟩ := answers o fine
  refine ⟨l, some a', ⟨answer, string ▸ begins, ?_⟩, seen, .some rel⟩
  rintro _ ⟨⟩
  exact ⟨string ▸ all, (congrArg BinaryTree.prefixCode code).trans (bitsOf_of_read spelt.symm)⟩

end Letters

variable {α α' β β' : Type} [Enc α] [Enc α'] [Enc β] [Enc β'] {F c} {x : α} {x' : α'} {good : β → Prop}
  {p : Procedure β'} {w : ℕ}

private theorem exists_of_map {γ : Type} {A : Set (PMF γ)} {o} (h : ∃ μ ∈ PMF.map some '' A, o ∈ μ.support) :
    ∃ μ ∈ A, ∃ a ∈ μ.support, o = some a := by
  obtain ⟨_, ⟨μ, mem, rfl⟩, drawn⟩ := h
  obtain ⟨a, occurs, rfl⟩ := (PMF.mem_support_map_iff ..).1 drawn
  exact ⟨μ, mem, a, occurs, rfl⟩

theorem _root_.QL.Part3.Samples.carriesOut {t : Alg SamplingAndCoins β} {D B T} (h : Part3.Samples F c x t good D B T)
    (input : enc x = enc x') (short : t.Sure ((IsBrief c).add ⊤) (bitSize · < w))
    (follows : ∀ V, SeesSamples V (fun I => call I) → Refines (t.Shown V) p fun y y' => enc y' = enc y) :
    CarriesOut F x' (samplingOracles c) p := by
  refine carriesOut_of h.classical h.executes h.begun input (fun _ _ => kept_given samplers_le fun _ => rfl)
    (short.subst_asked ?_) (shown_subst (t := t) ▸ follows _ ⟨quiet_messages.withCalls _, fun I => ?_, fun _ _ _ => id⟩)
  · rintro (I | n) - _ out
    · obtain ⟨_, drawn, rfl⟩ := out
      obtain ⟨μ, mem, a, occurs, rfl⟩ := exists_of_map drawn
      exact mem a occurs
    · trivial
  · exact refines_call rfl fun o drawn => have ⟨_, _, a, _, e⟩ := exists_of_map drawn; ⟨a, a, e, rfl, e ▸ rfl⟩

theorem _root_.QL.Part3.Consults.carriesOut {k a₀} {t : Alg (Two (EN k)) β} {D B B' T}
    (h : Part3.Consults F c a₀ x t good D B B' T) (input : enc x = enc x') (short : t.Sure ⊤ (bitSize · < w))
    (follows : ∀ V, Sees V (.called (2 ^ k)) → Refines (t.Shown V) p fun y y' => enc y' = enc y) :
    CarriesOut F x' (twoOracles (thetaBasis k) (samplingOracles c) (IsPlaneAnswer (thetaBasis k))) p := by
  refine carriesOut_of h.classical h.executes h.begun input (fun _ _ => Pulls.kept (query := writeBoth)
      (answer := writeReply) (Sum.rec (fun _ => rfl) fun q => congrArg _ (writeQuery_spec q).1)
      (Sum.rec (fun _ _ => rfl) enc_writeAnswer)
      (pulls samplers_le fun q y any => (exists_answer any).imp fun _ e => ⟨trivial, e⟩) fun _ => rfl)
    (short.subst_asked fun _ _ _ _ => trivial)
    (shown_subst (t := t) ▸ follows _ ⟨quiet_messages.withCalls _, fun I => ?_, fun _ _ _ => id, fun q => ?_⟩)
  · exact refines_call rfl fun o drawn => have ⟨_, _, a, _, e⟩ := exists_of_map drawn; ⟨a, a, e, rfl, e ▸ rfl⟩
  · exact .mark_bind rfl <| refines_call (congrArg _ (writeQuery_spec q).1) fun o drawn =>
      have ⟨_, _, a, _, e⟩ := exists_of_map drawn; ⟨a, _, e, enc_writeAnswer q a, e ▸ rfl⟩

end QL.P01
