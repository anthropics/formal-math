/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Letters.Close
public import QL.Machine.Recorded.TraceSide

/-! # What a run shows of queries and answers that travel bit by bit -/

public section

namespace QL

open Alg Crypto Machine
open scoped ENNReal

/-- A fact `J` on the events that precede a call is handed on, as long as all events are `good`; then each event has the
property `P`. -/
theorem Alg.Shown.handed {S : Interface} {E α : Type} {D : Display S E} {ans : AllowedAnswers S} {t : Alg S α}
    {J good : List E → Prop} {P : E → Prop} (back : ∀ μ l, good (μ ++ l) → good μ)
    (calls : ∀ q, t.Asked ans q → ∀ μ l o, J μ → good (μ ++ l) → D.call q l o →
      (∀ e ∈ l, P e) ∧ ∀ a ∈ o, ans q a ∧ J (μ ++ l))
    (notes : ∀ v μ l o, J μ → D.note v l o → (∀ e ∈ l, P e) ∧ J (μ ++ l)) {μ l o} (start : J μ) (fine : good (μ ++ l))
    (run : t.Shown D l o) : (∀ e ∈ l, P e) ∧ ∀ a ∈ o, t.Out ans a ∧ J (μ ++ l) := by
  induction t generalizing μ l with
  | pure a =>
    obtain ⟨rfl, value⟩ := run
    exact ⟨nofun, fun b hb => ⟨value b hb, by simpa using start⟩⟩
  | ask q => exact calls q rfl μ l o start fine run
  | note v => exact (notes v μ l o start run).imp_right fun now _ _ => ⟨rfl, now⟩
  | bind t k ih ih' =>
    obtain ⟨run, rfl⟩ | ⟨l₁, a, l₂, first, rest, rfl⟩ := run
    · exact ⟨(ih (fun q o => calls q (.inl o)) start fine run).1, nofun⟩
    rw [← List.append_assoc] at fine ⊢
    obtain ⟨early, after⟩ := ih (fun q o => calls q (.inl o)) start (back _ _ fine) first
    obtain ⟨late, last⟩ := ih' a (fun q o => calls q (.inr ⟨a, (after a rfl).1, o⟩)) (after a rfl).2 fine rest
    exact ⟨List.forall_mem_append.2 ⟨early, late⟩, fun b hb => ⟨⟨a, (after a rfl).1, (last b hb).1⟩, (last b hb).2⟩⟩
  | loop b s ih =>
    suffices ∀ {s' l o}, Behavior.Rounds (fun s => (b s).Shown D) s' l o → ∀ μ, Reach ans b s s' → J μ →
        good (μ ++ l) → (∀ e ∈ l, P e) ∧ ∀ a ∈ o, (loop b s).Out ans a ∧ J (μ ++ l) from
      this run μ .refl start fine
    intro s' l o run
    induction run with intro μ reach start fine
    | within one | ended one => exact ⟨(ih _ (fun q o => calls q ⟨_, reach, o⟩) start fine one).1, nofun⟩
    | last one =>
      refine (ih _ (fun q o => calls q ⟨_, reach, o⟩) start fine one).imp_right fun after a same => ?_
      exact Option.some.inj same ▸ (after _ rfl).imp_left fun out => ⟨_, reach, out⟩
    | more one _ rest =>
      rw [← List.append_assoc] at fine ⊢
      obtain ⟨early, after⟩ := ih _ (fun q o => calls q ⟨_, reach, o⟩) start (back _ _ fine) one
      exact (rest _ (reach.tail (after _ rfl).1) (after _ rfl).2 fine).imp_left fun late =>
        List.forall_mem_append.2 ⟨early, late⟩

namespace Common.Letter

variable {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] {L : OracleClass I O} {u : I → ℕ} {x : I}
  {μ l : List (Sight (oracleAndCoin 64))}

/-- The exchanges among events. -/
abbrev among (l : List (Sight (oracleAndCoin 64))) : Transcript (oracleAndCoin 64) := exchanges (l.map (·.1))

/-- Those with the oracle, the latest first. -/
abbrev heard (l : List (Sight (oracleAndCoin 64))) : List (BitVec 64 × BitVec 64) :=
  (Transcript.base ((among l).reverse : Transcript (oracleAndCoin 64))).log

theorem heard_append : heard (μ ++ l) = heard l ++ heard μ := by
  simp only [heard, among, exchanges_seen_append, List.reverse_append, Transcript.base, Transcript.log,
    List.filterMap_append]

theorem AnswersFit.suffix {log log' : List (BitVec 64 × BitVec 64)} (kept : AnswersFit L u log)
    (le : log' <:+ log) :
    AnswersFit L u log' := fun e earlier x last => kept e earlier x (last.trans le)

theorem AnswersFit.before (kept : AnswersFit L u (heard (μ ++ l))) : AnswersFit L u (heard μ) :=
  kept.suffix (heard_append ▸ List.suffix_append ..)

/-- The answers so far have a bound in common. -/
theorem AnswersFit.uniform {log : List (BitVec 64 × BitVec 64)} (kept : AnswersFit L u log) :
    AnswersFit L (fun _ => log.length) log := fun e earlier x last fetch asked => by
  have now := kept e earlier x last fetch asked
  revert now
  cases bit e.2
  exacts [id, fun _ => (length_desk_le earlier).trans_lt last.length_le]

theorem among_note {v o}
    (note : (askDisplay (I := Option Bool) (O := fun _ => Option Bool) (fun _ => 32) 64).note v l o) :
    among l = [] := by
  obtain ⟨first, l, rfl, idle, ⟨rfl, -⟩ | ⟨_, records, -⟩⟩ := note <;> refine (exchanges_idle_append idle).trans ?_
  exacts [rfl, by rw [records]; simp [exchanges]]

/-- A text that makes no call shows no exchange. -/
theorem among_of_silent {γ : Type} {t : Alg (Ask I O) γ} {o} (silent : t.Asks ⊤ ⊥)
    (run : (t.subst chat).Shown (askDisplay (fun _ => 32) 64) l o) : among l = [] :=
  have ⟨_, _, empty⟩ := (shown_subst ▸ run :).exists_rel (R := fun l _ => among l = []) (ans := ⊤)
    (fun _ _ _ _ => trivial) rfl (fun first rest => (exchanges_seen_append ..).trans (congrArg₂ _ first rest))
    (fun q asked => (silent q asked).elim) fun _ l _ note => ⟨l, note, among_note note⟩
  empty

/-- The calls for bits and the coin. -/
private abbrev seen : Display sig (Sight (oracleAndCoin 64)) := askDisplay (fun _ => 32) 64

private theorem shown_letter {y : Option Bool} {o} (run : (query y : Alg sig _).Shown seen l o) :
    among l = [] ∧ o = none ∨
      ∃ a, among l = [⟨some none, word 64 (bitsOf y), a⟩] ∧ ∀ b ∈ o, Option.join b = bit a := by
  obtain ⟨first, l, rfl, idle, ⟨rfl, rfl⟩ | ⟨b, ⟨_, a, ⟨-, rfl⟩, read, events⟩, same⟩⟩ := run
  · exact .inl ⟨exchanges_idle_append idle, rfl⟩
  refine .inr ⟨a, (exchanges_idle_append idle).trans (events ▸ rfl), fun _ hb => same _ hb ▸ Option.ext fun c => ?_⟩
  rw [bit_eq_some, Option.join_eq_some_iff, read.2]
  exact and_iff_left (show (enc (some c)).size ≤ 32 by cases c <;> decide)

private theorem heard_letter {q a} (one : among l = [⟨some none, q, a⟩]) : heard (μ ++ l) = (q, a) :: heard μ := by
  rw [heard_append, heard, one]
  rfl

private theorem shown_send {rest sent : List Bool} {o} (now : pending (heard μ) = (sent, []))
    (run : (forEach rest () fun b _ => (query (some b) : Alg sig _).bind fun _ => .pure ()).Shown seen l o) :
    (among l).length ≤ rest.length ∧ (o ≠ none → pending (heard (μ ++ l)) = (sent ++ rest, [])) := by
  induction rest generalizing sent μ l with
  | nil =>
    cases run with
    | within one | last one | ended one => exact one.1 ▸ ⟨le_rfl, fun _ => by simpa using now⟩
    | more one => cases one.2 _ rfl
  | cons b rest ih =>
    cases run with
    | within one =>
      obtain ⟨⟨one, -⟩ | ⟨_, _, _, one, ⟨rfl, -⟩, rfl⟩, -⟩ | ⟨_, _, _, one, ⟨rfl, -⟩, rfl⟩ := one
      rotate_right
      obtain ⟨_, one, -⟩ := shown_map.1 one
      all_goals obtain ⟨calls, -⟩ | ⟨_, calls, -⟩ := shown_letter one <;> simp [calls]
    | last one | ended one => obtain ⟨_, -, ⟨⟩⟩ := shown_map.1 one
    | more one later =>
      obtain ⟨_, round, ⟨⟩⟩ := shown_map.1 one
      obtain ⟨_, one, -⟩ := (shown_map (t := query (some b))).1 round
      obtain ⟨-, ⟨⟩⟩ | ⟨a, calls, -⟩ := shown_letter one
      have next := ih (sent := sent ++ [b]) (by rw [heard_letter calls, pending, bit_word, now]; rfl) later
      rw [among, exchanges_seen_append, List.length_append, ← List.append_assoc, ← among, calls]
      exact ⟨(add_comm 1 _).trans_le (Nat.succ_le_succ next.1), by simpa using next.2⟩

private theorem shown_fetch {p : List Bool} {o} (now : pending (heard μ) = (bitsOf x, p)) (short : p.length ≤ u x)
    (kept : AnswersFit L u (heard (μ ++ l)))
    (run : (loop (fun l => (query none : Alg sig _).bind fun o =>
      .pure (o.join.elim (.inr (read l : Option (O x))) fun b => .inl (l ++ [b]))) p).Shown seen l o) :
    (among l).length + p.length ≤ u x + 1 ∧ ∀ a ∈ o, pending (heard (μ ++ l)) = ([], []) ∧ ∃ ν ∈ L x,
      a ∈ ν.support := by
  have letter {μ l p a} (now : pending (heard μ) = (bitsOf x, p)) (kept : AnswersFit L u (heard (μ ++ l)))
      (calls : among l = [⟨some none, word 64 (bitsOf (none : Option Bool)), a⟩]) :
      (bit a).elim (pending (heard (μ ++ l)) = ([], []) ∧ ∃ ν ∈ L x, read p ∈ ν.support) fun b =>
        pending (heard (μ ++ l)) = (bitsOf x, p ++ [b]) ∧ p.length < u x := by
    rw [heard_letter calls] at kept ⊢
    have allowed := kept _ _ x List.suffix_rfl (bit_word none) (by rw [now])
    rw [pending, bit_word, now] at *
    cases e : bit a <;> simp_all
  replace run : Behavior.Rounds _ p l o := run
  induction run generalizing μ with
  | within one =>
    obtain ⟨one, -⟩ | ⟨_, _, _, one, ⟨rfl, -⟩, rfl⟩ := one <;>
      obtain ⟨calls, -⟩ | ⟨_, calls, -⟩ := shown_letter one <;> simp [calls] <;> omega
  | last one | ended one =>
    obtain ⟨b, one, result⟩ := shown_map.1 one
    obtain ⟨-, ⟨⟩⟩ | ⟨a, calls, read⟩ := shown_letter one
    have ends := letter now kept calls
    rw [← read b rfl] at ends
    obtain e | ⟨c, e⟩ := Option.eq_none_or_eq_some b.join <;> rw [e] at result ends <;> cases result
    exact ⟨by rw [calls, List.length_singleton]; omega, by rintro _ ⟨⟩ <;> exact ends⟩
  | more one _ ih =>
    obtain ⟨b, one, result⟩ := shown_map.1 one
    obtain ⟨-, ⟨⟩⟩ | ⟨a, calls, read⟩ := shown_letter one
    rw [← List.append_assoc] at kept ⊢
    have goes := letter now kept.before calls
    rw [← read b rfl] at goes
    obtain e | ⟨c, e⟩ := Option.eq_none_or_eq_some b.join <;> rw [e] at result goes <;> cases result
    have next := ih goes.1 (by simpa using goes.2) kept
    rw [among, exchanges_seen_append, List.length_append, ← among, calls]
    exact next.imp_left (by simp only [among, List.length_append, List.length_singleton]; omega)

/-- A call that begins when no message is under way shows a bounded number of exchanges; its answer is possible for
`L`, and no message is under way after it. -/
theorem shown_chat {q o} (clean : pending (heard μ) = ([], [])) (kept : AnswersFit L u (heard (μ ++ l)))
    (run : (chat (O := O) q).Shown (askDisplay (fun _ => 32) 64) l o) :
    (among l).length ≤ q.elim id (fun x => bitSize x + u x + 1) ∧
      ∀ a ∈ o, pending (heard (μ ++ l)) = ([], []) ∧ AllowedAnswers.add ⊤ (Laws.ans (S := askSig I O) L) q a := by
  obtain n | x := q
  · obtain ⟨first, l, rfl, idle, xs, events, few, -⟩ := run
    have tosses : among (first ++ l) = xs.map fun x => ⟨none, (0 : BitVec 0), x⟩ :=
      (exchanges_idle_append idle).trans (by rw [events]; simp [exchanges, List.filterMap_map])
    refine ⟨by simpa [tosses] using few, fun _ _ => ⟨?_, trivial⟩⟩
    rw [heard_append, heard, tosses]
    simpa [Transcript.base, Transcript.log, List.filterMap_map] using clean
  obtain ⟨run, rfl⟩ | ⟨l₁, _, l₂, first, rest, rfl⟩ := run
  · exact ⟨(shown_send clean run).1.trans (Nat.le_add_right ..) |>.trans (Nat.le_succ _), nofun⟩
  rw [← List.append_assoc] at kept ⊢
  obtain ⟨sent, now⟩ := shown_send clean first
  obtain ⟨fetched, after⟩ := shown_fetch (now nofun) (Nat.zero_le _) kept rest
  rw [among, exchanges_seen_append, List.length_append]
  exact ⟨(Nat.add_le_add sent fetched).trans_eq (add_assoc ..).symm, after⟩

end Common.Letter

end QL
