/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Long.Both
public import QL.Host.Told.Handing
public import QL.Host.Told.Prefaced
import QL.Machine.Recorded.TraceSide
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Rules.Trees
import QL.Run.Long.Library.Lists.Tables
import QL.Data.Basic.Prefix

/-! # A text computes a value, and any given program is run on it

The program of the text hands the words of the value over; they take the place of the input. -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape Crypto
open Machine (Rec port exchanges louder Hands Prefaces)

section
variable {α β γ : Type}

/-- A record, as an exchange with the oracle that stands for the recorder. -/
private abbrev recorded (x : Crypto.Word) : Exchange (recording port).inLen (recording port).outLen :=
  ⟨none, x, (0 : BitVec 0)⟩

variable [Enc γ] (noted : α × UnaryNumber → β → List Crypto.Word → Prop)
  (ans : AllowedAnswers (noInterface ⊞ progSig α β))

/-- A call of the given program shows its records. -/
private abbrev recordsOf (q : α × UnaryNumber) (y : β) (es : Transcript (recording port)) : Prop :=
  ans (.inr q) y ∧ ∃ l, noted q y l ∧ es = l.map recorded

/-- A call of the port shows the words that are handed over. -/
private abbrev wordsFor (q : γ × UnaryNumber) (_ : Unit) (es : Transcript (recording port)) : Prop :=
  es = (wordsOf q.1).map (⟨some none, ·, (0 : BitVec 0)⟩)

private abbrev handSeen : Display (twoSig α β γ Unit) (Sight (recording port)) :=
  bothSeen (recordsOf noted ans) wordsFor

variable {noted ans} {t : Alg (noInterface ⊞ progSig α β) γ} {s : List (Sight (recording port))} {y : γ}

private theorem out_of_shown (h : t.inl.Shown (handSeen (γ := γ) noted ans) s (some y)) : t.Out ans y := by
  refine out_inl.1 (h.out (ans := ans.add ⊤) ?_)
  rintro ((e | q) | q) _ _ call
  exacts [e.elim, (exchanged_spec call).1, trivial]

/-- What holds of the records of all calls holds of all exchanges. -/
private theorem forall_of_shown (h : t.inl.Shown (handSeen (γ := γ) noted ans) s (some y)) {P : _ → Prop}
    (all : ∀ q b l, noted q b l → ∀ x ∈ l, P (recorded x)) : ∀ c ∈ exchanges (s.map (·.1)), P c := by
  have once {δ} {R : δ → List (Sight (recording port)) → Prop} {l o} (call : (Behavior.once R).framed l o)
      (all : ∀ b l, R b l → ∀ c ∈ exchanges (l.map (·.1)), P c) : ∀ c ∈ exchanges (l.map (·.1)), P c := by
    obtain ⟨_, l, rfl, idle, ⟨rfl, -⟩ | ⟨b, seen, -⟩⟩ := call <;> rw [Machine.exchanges_idle_append idle]
    exacts [nofun, all b l seen]
  refine (h.exists_rel (ans := ⊤) (R := fun l _ => ∀ c ∈ exchanges (l.map (·.1)), P c) (fun _ _ _ _ => trivial) nofun
    (fun early late => Machine.exchanges_seen_append .. ▸ List.forall_mem_append.2 ⟨early, late⟩) ?_
    fun v l _ note => ⟨l, note, once note fun _ _ events => by rw [events]; simp [exchanges]⟩).choose_spec.2
  rintro ((e | q) | q) asked l _ call
  · exact Empty.elim e
  · refine ⟨l, call, once call ?_⟩
    rintro b _ ⟨_, ⟨-, l, noted, rfl⟩, events⟩
    rw [events]
    simpa [exchanges] using all q b l noted
  · exact have ⟨_, _, e⟩ := asked_subst asked; nomatch e

/-- The value of the text goes to the port. -/
private abbrev handed (t : Alg (noInterface ⊞ progSig α β) γ) : Alg (twoSig α β γ Unit) Unit :=
  t.inl.bind fun v => ask (S := twoSig α β γ Unit) (.inr (v, ⟨0⟩))

private theorem fetched_handed [Enc α] [Enc β] {A Q S} {TA : α → ℕ} (replies : ∀ q : α × UnaryNumber, t.Asked ans
    (.inr q) →
      Reply (recording port) A q (TA q.1) S (recordsOf noted ans q)) (calls : t.total ans (callTime TA) ≤ (Q : ℕ)) :
    BothFetched (ar := recording port) (handing A Q S) (Sum.elim (callTime TA) 0) (ans.add ⊤) (handed t)
      (recordsOf noted ans) wordsFor := by
  constructor <;> rintro q (asked | ⟨_, -, ⟨⟩⟩)
  · obtain ⟨_, asked, ⟨⟩⟩ := asked_subst asked
    have ⟨_, returns, all⟩ := replies q asked
    exact { Reply.fetched ⟨_, returns, all.mono fun _ _ => .imp fun _ r => ⟨⟨r.1.1, r.1⟩, r.2⟩⟩
      (Nat.cast_le.1 (asked.le_total.trans calls)) with }
  · exact have ⟨_, _, e⟩ := asked_subst asked; nomatch e
  · refine ⟨rfl, le_rfl, Comp.classical_map.2 Machine.classical_hands, fun _ _ path => ?_⟩
    obtain ⟨_, sent, rfl⟩ := ITree.path_map.1 path
    exact ⟨rfl, (), ⟨trivial, (Machine.all_hands.path sent).trans (by rw [wordsOf_eq])⟩, by decide⟩

/-- A program that shows such calls records words and hands the value over. -/
private theorem exists_hands {δ : Type} [Enc δ] {x : δ} {V} {N S : ℕ} {ok : Unit → Prop}
    (time : TimeWithOracles (recording port) V x N (space := S) ok)
    (shows : BehavesOn ⊤ V x ((handed t).Shown (handSeen noted ans))) :
    ∃ l s y, t.inl.Shown (handSeen (γ := γ) noted ans) s (some y) ∧ exchanges (s.map (·.1)) = l.map recorded ∧
      Hands V (wordsOf x) l (wordsOf y) N (S + (wordsOf x).length : ℕ) := by
  obtain ⟨f, _, all⟩ := time.exists_out
  obtain ⟨p, r, path⟩ := all.exists_path
  obtain ⟨_, _, shown, -, events⟩ := Executes.of_calls shows.choose_spec time.1 path
  obtain ⟨s, y, _, first, second, rfl⟩ := shown_bind.1 shown
  obtain ⟨l, records⟩ : ∃ l : List Crypto.Word, exchanges (s.map (·.1)) = l.map recorded := by
    have all := forall_of_shown first (P := (· ∈ Set.range recorded)) fun _ _ _ _ x _ => ⟨x, rfl⟩
    generalize exchanges (s.map (·.1)) = es at all
    induction es with
    | nil => exact ⟨[], rfl⟩
    | cons _ _ ih =>
      obtain ⟨⟨x, rfl⟩, rest⟩ := List.forall_mem_cons.1 all
      exact have ⟨l, e⟩ := ih rest; ⟨x :: l, congrArg _ e⟩
  rw [Machine.exchanges_seen_append, records, exchanged_spec second] at events
  have run := Prog.runs_guest all.total
  rw [Machine.eq_hands (Prog.Classical.tree time.1 f) path events.symm] at run
  obtain ⟨-, -, steps, space⟩ := all.path path
  exact ⟨l, s, y, first, records, time.1, Nat.cast_le.1 time.length_le, (run.rel (ITree.rel_map ..).flip).mono
    fun _ _ _ ⟨_, same, _, time, room⟩ => ⟨time.trans_le (same ▸ Nat.cast_le.1 steps),
      Nat.cast_le.2 (room.trans (Nat.add_le_add_right (same ▸ Nat.cast_le.1 space) _))⟩⟩

end

variable {ι : Type} {α γ α' β' : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (γ i)] [∀ i, Enc (α' i)]
  [∀ i, Enc (β' i)] [∀ i, Enc.Injective (β' i)] {x : ∀ i, α i} {y : ∀ i, γ i} {sz T : ι → ℕ} {M : ι → ℕ∞}

/-- `F` turns the start with `x` into the start with `y`. -/
abbrev Tape.HandsOn {α γ : Type} [Enc α] [Enc γ] (F : Prog (Adjoin Empty) Empty) (x : α) (l : List Crypto.Word) (y : γ)
    (T S : ℕ) : Prop := Prefaces F [(wordsOf x).length] (wordsOf x) l [(wordsOf y).length] (wordsOf y) T S

private theorem taking_le {w K T z z' m n : ℕ} (short : w ≤ K * (T + 1)) (factor : 1201 * (z + K + 6) ≤ z')
    (hm : T + 1 ≤ m) (hn : m ≤ n) : 40 * (m * z + w + 5) ≤ m * z' ∧ n * z + w + 600 * (m * z + w + 4) ≤ n * z' := by
  have more := short.trans (Nat.mul_le_mul_left K hm)
  constructor <;> refine le_trans ?_ (Nat.mul_le_mul_left _ factor)
  · nlinarith [Nat.zero_le (m * z)]
  · nlinarith [Nat.mul_le_mul_right z hn, Nat.mul_le_mul_right K hn, Nat.zero_le (n * z)]

section
variable {ans : ∀ i, AllowedAnswers (noInterface ⊞ progSig (α' i) (β' i))}
  {t : ∀ i, Alg (noInterface ⊞ progSig (α' i) (β' i)) (γ i)} (h : Paced (bare sz) (fun i => [enc (x i)]) T M ans t)
  (input : Fit (bare sz) (fun i => T i) fun i => leafCount (x i)) (sure : ∀ i, (t i).Sure (ans i) (· = y i))
include h input sure

/-- The records of the given program are passed on. -/
private theorem Paced.exists_passing : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ A i (Q S : ℕ) (TA : α' i → ℕ) noted,
      (∀ q : α' i × UnaryNumber, (t i).Asked (ans i) (.inr q) → Reply (recording port) A q (TA q.1) S
        (recordsOf noted (ans i) q)) →
      (t i).total (ans i) (callTime TA) ≤ Q →
      ∃ l seen, (t i).inl.Shown (handSeen (γ := γ i) noted (ans i)) seen (some (y i)) ∧
        exchanges (seen.map (·.1)) = l.map recorded ∧ HandsOn (s.handing A) (x i) l (y i)
          ((T i + Q + A.length + 1) * (sz i + 2) ^ C) ((T i + Q + S + A.length + 1) * (sz i + 2) ^ C) := by
  have paced : Paced (bare sz) (fun i => [enc (x i)]) T M (fun i => (ans i).add ⊤) fun i => handed (t i) := by
    have first : Paced (bare sz) (fun i => [enc (x i)]) T M
        (fun i => (ans i).add (⊤ : AllowedAnswers (progSig (γ i) Unit))) fun i => (t i).inl := h.inl
    refine first.bind (k := fun i v => ask (S := twoSig (α' i) (β' i) (γ i) Unit) (.inr (v, ⟨0⟩))) ?_
    exact .call (A := fun _ _ => Unit) (first.var.mk (.const (UnaryNumber.mk 0)))
      (.of_fit (.const 1) fun _ _ _ => le_rfl) (.of_fit (.const 1) fun _ _ _ => le_rfl)
  obtain ⟨s, C, H⟩ := paced.exists_both input
  obtain ⟨K, hK, words⟩ := (input.mul (.const 2)).exists_nat
  obtain ⟨D, hD⟩ := ((PBd.const 1201).mul ((((PBd.sz.add (.const 2)).pow C).add hK).add (.const 6))).exists_le
  refine ⟨s, D, fun A i Q S TA noted replies calls => ?_⟩
  have total : (handed (t i)).total ((ans i).add ⊤) (Sum.elim (callTime TA) 0) ≤ Q + (0 : ℕ) :=
    total_bind_le ((wp_inl _).trans_le calls) fun _ _ => total_ask_le _
  obtain ⟨time, shows⟩ := H i _ (recording port) (handing A Q S) (extHand A.tame) A.length Q S _ _ _
    (fun | none | some none => le_rfl) lends_handing (classical_extHand A.classical_tame) length_extHand time_handing
    (fetched_handed replies calls) (by simpa using total)
  obtain ⟨l, seen, _, first, records, hands⟩ := exists_hands time shows
  obtain rfl := sure i _ (out_of_shown first)
  have short : (wordsOf (x i)).length ≤ K i * (T i + 1) :=
    ((length_wordsOf_le_bitSize _).trans (length_bitsOf_le _)).trans (words i)
  have factor : 1201 * ((sz i + 2) ^ C + K i + 6) ≤ (sz i + 2) ^ D := hD i
  have ⟨steps, space⟩ := taking_le (m := T i + Q + A.length + 1) (n := T i + Q + S + A.length + 1) short factor
    (by omega) (by omega)
  exact ⟨l, seen, first, records, hands.prefaces.mono steps ((Nat.cast_add ..).ge.trans (Nat.cast_le.2 space))⟩

end

/-- The given program `W` is run with its records, and its output is handed over. -/
@[expose] def Tape.Source.relaying (s : Tape.Source) (W : Prog Empty Empty) : Prog (Adjoin Empty) Empty :=
  s.handing ((louder W).mapNames (Option.map Empty.elim) id)

/-- Closing: the given program `W` computes `y i`, which has fewer than `n i` words; the start with `x i` is turned into
the start with `y i`, and the records of `W` are passed on. -/
theorem Lng.exists_relaying [∀ i, Enc.Injective (γ i)] {n : ι → ℕ}
    (room : Lng (bare sz) (fun i => [enc (x i)]) T (fun _ => ⊤) fun i => (x i, UnaryNumber.mk (n i)))
    (fits : ∀ i, bitSize (y i) < 64 * n i) : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ (W : Prog Empty Empty) i (τ S : ℕ),
      DeterministicTime W (x i) τ (space := S) (· = y i) → ∃ l, Noted W (x i) (y i) l ∧
        HandsOn (s.relaying W) (x i) l (y i) ((T i + τ + 1) * (sz i + 2) ^ C) ((T i + τ + S + 1) * (sz i + 2) ^ C) := by
  let ans i : AllowedAnswers (noInterface ⊞ progSig (α i) (γ i)) := AllowedAnswers.add ⊤ fun _ (a : γ i) => a = y i
  have words : Fit (bare sz) (fun i => T i) fun i => leafCount (y i) := (room.snd.size.mul (.const 64)).of_le fun i =>
    ((leafCount_le_length_bitsOf _).trans (fits i).le).trans
      (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans_eq (size_ofUnary _).symm))
  obtain ⟨s, C, H⟩ := (Paced.call (A := fun i _ => γ i) (ans := ans) room
    (.of_fit words fun i a (o : a = y i) => o ▸ le_rfl) .top).exists_passing (y := y) room.fst.size fun _ _ => id
  refine ⟨s, C + 2, fun W i τ S run => ?_⟩
  have reply := DeterministicTime.reply_louder (ar := port) (q := (x i, ⟨n i⟩)) (ok := (· = y i))
    (run.mono le_rfl le_rfl fun _ e => ⟨e, e ▸ fits i⟩) rfl
  obtain ⟨l, _, shown, records, passes⟩ := H _ i (2 * τ) S (fun _ => 2 * τ) (fun q => Noted W q.1)
    (by rintro _ ⟨⟩; exact reply) (total_ask_le _)
  obtain ⟨-, l', noted, same⟩ := exchanged_spec shown
  obtain rfl : l' = l := List.map_injective_iff.2 (fun _ _ e => by cases e; rfl) (same.symm.trans records)
  have text : W.length ≤ τ := Nat.cast_le.1 (TimeWithOracles.length_le run)
  have four : 4 * (sz i + 2) ^ C ≤ (sz i + 2) ^ (C + 2) := by
    rw [pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (n := 2) le_add_self 2)
  rw [Prog.length_mapNames, Machine.length_louder] at passes
  refine ⟨l', noted, passes.mono (le_trans ?_ (Nat.mul_le_mul_left _ four))
    (Nat.cast_le.2 (le_trans ?_ (Nat.mul_le_mul_left _ four)))⟩ <;> rw [← mul_assoc] <;>
    exact Nat.mul_le_mul_right _ (by omega)

end QL
