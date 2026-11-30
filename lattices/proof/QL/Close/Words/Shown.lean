/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Close.Texts.ShownWords
import QL.Text.Alg.Records.Queries
import QL.Machine.Recorded.TraceSide
public import QLStatement.Base.Tie.Text.Queries
public import QL.Close.Short.WordView
public import QL.Close.Texts.Bits
import QL.Data.Basic.Prefix

/-! # From what the text on words shows to what the text shows -/

public section

namespace QL.Common

open Alg Machine
open scoped ENNReal

/-- The calls of an execution are asked. -/
theorem _root_.QL.Alg.Shown.asked {S : Interface} {α : Type} {ans : AllowedAnswers S} {t : Alg S α} {qs y q}
    (run : t.Shown (.queries ans) qs (some y)) (mem : q ∈ qs) : t.Asked ans q :=
  run.forall_mem Display.answers_queries (fun _ asked _ _ call => by simpa [call.1])
    (fun _ _ _ note => by simp [show _ = [] from note]) q mem

variable {I γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [∀ x, Dec (O x)] {bd : I → ℕ} {W : ℕ}
  {L : OracleClass I O}

/-- What is read from a fair answer is allowed. -/
theorem OracleClass.Fair.readUp {q a : BitVec W} (h : L.Fair W ⟨some none, q, a⟩) {y : I} (hq : IsQuery q y)
    (hb : 2 * bd y ≤ W) : (askLaws bd L).ans (.inr y) (readUp (bd y) (bitList a)) := by
  obtain ⟨μ, hμ, o, possible, holds⟩ := h y hq
  refine ⟨_, ⟨μ, hμ, rfl⟩, (PMF.mem_support_map_iff ..).2 ⟨o, possible, Option.ext fun z => ?_⟩⟩
  have length : (bitsOf z).length + 1 = 2 * leafCount z := length_bitsOf z
  have read : (enc z).prefixCode <+: bitList a ↔ o = some z ∧ (bitsOf z).length ≤ W := holds z
  simp only [clip, Option.filter_eq_some_iff, readUp_eq_some, read, decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨h.1, by omega⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

private theorem fits {α : Type} [Enc α] {a : BitVec W} {y : α} (h : Holds a y) : (bitsOf y).length ≤ W :=
  h.length_le.trans_eq (List.length_ofFn ..)

private theorem reads {α : Type} [Enc α] [Dec α] (a : BitVec W) (y : α) :
    readUp W (bitList a) = some y ↔ Holds a y := by
  have length : (bitsOf y).length + 1 = 2 * leafCount y := length_bitsOf y
  exact readUp_eq_some.trans ⟨And.left, fun h => ⟨h, by have := fits h; omega⟩⟩

/-- An oracle that obeys `L` gives fair answers only. -/
theorem Obeys.fair {K : AnswerLaw W} (h : Obeys K L) {s q a} (ha : K s q a ≠ 0) : L.Fair W ⟨some none, q, a⟩ := by
  intro x hq
  obtain ⟨μ, hμ, holds⟩ := h s q x hq
  have same := map_read_eq (keep := fun y => (bitsOf y).length ≤ W)
    (fun a y => (reads a y).trans (by simpa using fits)) (fun _ => of_decide_eq_true) holds
  obtain ⟨o, possible, e⟩ := (PMF.mem_support_map_iff ..).1 (same ▸ (PMF.mem_support_map_iff ..).2 ⟨a, ha, rfl⟩ :)
  exact ⟨μ, hμ, o, possible, fun y => by simp [← reads, ← e, Option.filter_eq_some_iff]⟩

/-- If all laws are allowed, all answers are fair. -/
theorem OracleClass.fair_univ : OracleClass.Fair (I := I) (O := O) (fun _ => .univ) W = ⊤ := by
  refine top_unique ?_
  rintro ⟨_ | _ | ⟨⟨⟩⟩, q, a⟩ -
  · trivial
  exact fun x _ => ⟨.pure (Common.readUp W (bitList a)), trivial, _, (PMF.mem_support_pure_iff ..).2 rfl,
    fun y => (reads a y).symm.trans ⟨fun e => ⟨e, fits ((reads a y).1 e)⟩, And.left⟩⟩

variable {t : Alg (Ask I O) γ} {ans : AllowedAnswers (Ask I O)} {allowed o} {l : List (Sight (oracleAndCoin W))}
  {fair : Crypto.Exchange (oracleAndCoin W).inLen (oracleAndCoin W).outLen → Prop}

/-- The text on words shows an execution of the text, with answers in `ans`. -/
theorem shown_of_inWords (coins : ∀ n, t.Asked ans (.inl n) → ∀ a, ans (.inl n) a)
    (wide : ∀ y, t.Asked ans (.inr y) → 2 * leafCount y ≤ W) (room : ∀ y, t.Asked ans (.inr y) → 2 * bd y ≤ W)
    (le : allowed ≤ Admitted (W := W) bd t ans)
    (h : (t.subst (inWords bd)).Shown (wordDisplay allowed) l o) :
    t.Shown ((askDisplay bd W).within ans) l o := by
  refine h.of_subst (D' := (askDisplay bd W).within ans) (ans' := ans) (by rfl) (fun _ _ _ h => h.2 _ rfl)
    fun q asked l o run => ⟨?_, ?_⟩
  · refine shown_inWords (Shown.mono (D := wordDisplay allowed) (fun _ _ _ h => h.1)
      (fun _ _ _ => id) run) ?_
    rintro y rfl
    exact ⟨(isQuery_word (wide y asked)).1, room y asked⟩
  · rintro a rfl
    exact sure_inWords_on coins wide q asked a (run.out fun _ _ _ h => by exact bitAns_mono le _ _ (h.2 _ rfl))

omit [∀ x, Dec (O x)]

/-- The exchanges `x`, the latest first, are those of the calls `qs`. -/
@[expose] def Seen (x : Crypto.Transcript (oracleAndCoin W)) (qs : List (Ask I O).Query) : Prop :=
  x.log.length = (qs.filterMap Sum.getLeft?).sum ∧ QueriesIn (· = (qs.filterMap Sum.getRight?).reverse) x.base.log

private theorem seen_of_shown {y} (run : t.Shown ((askDisplay bd W).within ans) l (some y)) :
    ∃ qs, t.Shown (.queries ans) qs (some y) ∧ Seen (exchanges (l.map (·.1))).reverse qs := by
  refine run.queries (R := fun l qs => Seen (exchanges (l.map (·.1))).reverse qs) (fun _ _ _ h => by exact h.2 _ rfl)
    ⟨rfl, _, .nil, rfl⟩ ?_ ?_ fun v l note => ?_
  · rintro _ _ _ _ ⟨coins, _, queries, rfl⟩ ⟨coins', _, queries', rfl⟩
    simp only [Seen, exchanges_seen_append, Crypto.Transcript.log, Crypto.Transcript.base, List.filterMap_append,
      List.reverse_append, List.length_append, List.sum_append]
    exact ⟨(add_comm ..).trans (congrArg₂ _ coins coins'), _, List.rel_append queries' queries, rfl⟩
  · rintro (n | x) l a ⟨call, -⟩
    · obtain ⟨first, l, rfl, idle, xs, calls, -, bits⟩ := call
      have length : xs.length = n := by simpa using congrArg List.length (bits a rfl)
      rw [exchanges_idle_append idle, calls]
      simp [Seen, QueriesIn, exchanges, Crypto.Transcript.log, Crypto.Transcript.base, List.filterMap_map, length]
    · obtain ⟨first, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, ⟨q, a, query, -, call⟩, -⟩⟩ := call
      rw [exchanges_idle_append idle, call]
      exact ⟨rfl, _, .cons query .nil, rfl⟩
  · obtain ⟨first, l, rfl, idle, ⟨-, ⟨⟩⟩ | ⟨_, records, -⟩⟩ := note
    rw [exchanges_idle_append idle, records]
    simp [Seen, QueriesIn, exchanges, Crypto.Transcript.log, Crypto.Transcript.base]

/-- The calls. On a fair branch, the output and the calls of a program that halts and executes a text are those of an
execution of the text. -/
theorem _root_.QL.Executes.seen {m N : ℕ} {P ps input 𝒪 r} {spells : BitVec m → γ → Prop}
    (h : Executes (oracleAndCoin W) fair ps input P (t.Shown ((askDisplay bd W).within ans)) spells)
    (halts : HaltsWith (oracleAndCoin W) P ps N input) (hr : r ∈ runsWith P ps N input 𝒪 m)
    (isFair : ∀ e ∈ r.side, fair e) :
    ∃ y qs, spells r.out y ∧ t.Shown (.queries ans) qs (some y) ∧ Seen r.side qs := by
  obtain ⟨l, y, run, out, side⟩ := h.side hr (weight_ne_zero halts.1 hr (halts.halted hr)) isFair
  obtain ⟨qs, shown, seen⟩ := seen_of_shown run
  exact ⟨y, qs, out, shown, by simpa only [side, List.reverse_reverse] using seen⟩

/-- What holds of the branches with fair answers holds with probability one if the oracle gives fair answers only. -/
theorem prob_eq_one_of_fair {m N : ℕ} {P ps input} (halts : HaltsWith (oracleAndCoin W) P ps N input)
    {K : OracleLaw (oracleAndCoin W)} (fairly : ∀ s o q a, K s o q a ≠ 0 → fair ⟨o, q, a⟩)
    {A : RunOutcome (oracleAndCoin W) m → Prop}
    (all : ∀ 𝒪, ∀ r ∈ runsWith P ps N input 𝒪 m, (∀ e ∈ r.side, fair e) → A r) : K.prob P ps N input A = 1 := by
  have possible (s : Crypto.Transcript (oracleAndCoin W)) (ne : K.chance s ≠ 0) : ∀ e ∈ s, fair e := by
    induction s with
    | nil => nofun
    | cons e s ih =>
      exact List.forall_mem_cons.2 ⟨fairly _ _ _ _ (right_ne_zero_of_mul ne), ih (left_ne_zero_of_mul ne)⟩
  have never : K.prob P ps N input (¬A ·) = 0 :=
    (OracleLaw.prob_eq_zero_iff halts.1).2 fun 𝒪 r hr _ ne => not_not_intro (all 𝒪 r hr (possible _ ne))
  exact prob_eq_one halts never never fun _ h _ => not_not.1 h

variable {α : Type} [Enc α] [Enc γ] {P : PolyOracleProgram} {u : ℕ} {x : α} {t : Alg (Ask I O) (Option γ)}

/-- `PolyOracleProgram.ExecutesOn`, with what is known of the answers. -/
@[expose] def PolyOracleProgram.Shows (P : PolyOracleProgram) (u : ℕ) (x : α) (bd : I → ℕ) (L : OracleClass I O)
    (t : Alg (Ask I O) (Option γ)) : Prop :=
  ∀ κ input, Gives κ input x → QL.Executes (oracleAndCoin (P.width κ u)) (L.Fair _) [κ, u] input P.prog
    (t.Shown ((askDisplay bd _).within (askLaws bd L).ans)) (m := P.width κ u) (orFailure Says)

theorem PolyOracleProgram.Shows.behaves (h : P.Shows u x bd L t) :
    P.Behaves u x L.Fair fun W => t.Shown (askDisplay bd W) :=
  fun κ input given => (h κ input given).mono fun _ o _ run out =>
    ⟨o, Behavior.to_loose (Shown.mono (D := .within ..) (fun _ _ _ h => h.1) (fun _ _ _ => id) run), out⟩

theorem PolyOracleProgram.Shows.executesOn [total : L.Total] (h : P.Shows u x bd L t) : P.ExecutesOn u x bd L t :=
  ⟨total, h.behaves⟩

theorem PolyOracleProgram.ExecutesOn.executes [∀ x, Dec (O x)] (h : P.ExecutesOn u x bd (fun _ => .univ) t) :
    P.Executes u x bd t :=
  fun κ input given => by simpa only [OracleClass.fair_univ] using h.2 κ input given

/-- The queries of the program are those of an execution of the text. -/
theorem PolyOracleProgram.Shows.asks [∀ x, Dec (O x)] (h : P.Shows u x bd L t) (halts : P.Halts u x) {E : List I → Prop}
    (seen : ∀ qs o, t.Shown (.queries (askLaws bd L).ans) qs (some o) → E (qs.filterMap Sum.getRight?).reverse) :
    P.Asks u x L E := fun κ input given K obeys =>
  prob_eq_one_of_fair (halts κ input given) (by rintro _ (_ | _ | ⟨⟨⟩⟩) _ _ ne; exacts [trivial, obeys.fair ne])
    fun _ _ hr fair =>
      have ⟨o, qs, _, shown, _, _, queries, e⟩ := (h κ input given).seen (halts κ input given) hr fair
      ⟨_, queries, e ▸ seen qs o shown⟩

theorem PolyOracleProgram.Shows.spends [∀ x, Dec (O x)] (h : P.Shows u x bd L t) (halts : P.Halts u x)
    {p : I → ℕ} {Q : ℕ} (hQ : t.wp ((Laws.on (askLaws bd L).ans).fn (Sum.elim 0 fun y => p y)) 0 0 ≤ Q) :
    P.Spends u x L p Q := by
  refine h.asks halts fun qs _ run => ?_
  have paid := (le_self_add.trans (run.sum_le_wp (f := 0))).trans hQ
  have same : (qs.map (Sum.elim 0 fun y => (p y : ENNReal))).sum =
      (((qs.filterMap Sum.getRight?).reverse.map p).sum : ℕ) := by
    clear run paid
    induction qs with
    | nil => simp
    | cons q qs ih => cases q <;> simp [ih, add_comm, List.filterMap_cons]
  exact_mod_cast same.ge.trans paid

theorem PolyOracleProgram.Shows.calls [∀ x, Dec (O x)] (h : P.Shows u x bd L t) (halts : P.Halts u x) {ok : I → Prop}
    {Q : ℕ∞} (asks : t.Asks (askLaws bd L).ans (Sum.elim ⊤ ok))
    (hQ : t.wp ((Laws.on (askLaws bd L).ans).fn queryPrice) 0 0 ≤ Q) :
    P.Asks u x L fun l => l.length ≤ Q ∧ ∀ y ∈ l, ok y := by
  refine h.asks halts fun qs _ run => ⟨?_, fun y hy => asks (.inr y) (run.asked (by simpa using hy))⟩
  have count := run.countP_le (c := Sum.isRight) (p := queryPrice) (by rintro (_ | _) <;> simp [queryPrice])
  have same : (qs.filterMap Sum.getRight?).length = qs.countP Sum.isRight :=
    List.length_filterMap_eq_countP.trans (List.countP_congr (by rintro (_ | _) <;> simp))
  rw [List.length_reverse, same]
  exact_mod_cast (count.trans hQ : ((qs.countP Sum.isRight : ℕ∞) : ENNReal) ≤ Q)

theorem PolyOracleProgram.Shows.noCoin [∀ x, Dec (O x)] (h : P.Shows u x bd (fun _ => .univ) t) (halts : P.Halts u x)
    (silent : t.Asks (askLaws bd fun _ => .univ).ans (Sum.elim ⊥ ⊤)) : P.NoCoin u x := by
  intro κ input given 𝒪 r hr
  obtain ⟨c, mem, rfl⟩ := List.mem_map.1 hr
  obtain ⟨_, qs, -, run, coins, -⟩ := (h κ input given).seen (halts κ input given) (List.mem_map_of_mem mem)
    (OracleClass.fair_univ (O := O) ▸ fun _ _ => trivial)
  exact List.eq_nil_of_length_eq_zero (coins.trans (List.sum_eq_zero fun n hn =>
    (silent (.inl n) (run.asked (by simpa using hn))).elim))

end QL.Common
