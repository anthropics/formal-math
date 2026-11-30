/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Letters
public import QL.Close.Words.Shapes
import QL.Data.Basic.Prefix
public import QL.Prob.Laws.Given

/-! # Oracles that answer bit by bit: the law of an answer; such oracles exist -/

public section

namespace QL.Common

open Crypto
open scoped ENNReal

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ]

open Letter

variable (P : BitwiseOracleProgram) (x : α) (L : OracleClass I O)

/-- With every oracle of `L`, however long its answers may be, the program halts with a `good` output with probability
at least `p`. This is the form for a subroutine that is only supposed to exist. -/
@[expose] def BitwiseOracleProgram.MeetsWithEvery (p : ℝ) (good : γ → Prop) : Prop :=
  ∀ K : AnswerLaw 64,
    AnswersByLetters K L → .ofReal p ≤ ⨆ T, K.law.prob (m := T) P.prog [(wordsOf x).length] T (wordsOf x)
    fun r => ∃ y, good y ∧ Says r.out y

/-- There are oracles of `L`, and with each of them the program halts with a `good` output with probability at least
`p`. -/
@[expose] def BitwiseOracleProgram.Meets (p : ℝ) (good : γ → Prop) : Prop := L.Total ∧ P.MeetsWithEvery x L p good

end QL.Common

open scoped ENNReal

namespace QL.Common

open Crypto

namespace Letter

variable {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ] {L : OracleClass I O} {u : I → ℕ}

/-- The word for a bit, or for no bit. -/
noncomputable abbrev wordOf (c : Option Bool) : BitVec (64 * 1) := word (64 * 1) (bitsOf c)

theorem bit_wordOf (c : Option Bool) : bit (wordOf c) = c := by
  have holds (b : Bool) : Holds (wordOf c) (some b) ↔ some b = c := holds_word_iff (by cases b <;> decide)
  obtain _ | _ | _ := c <;> simp [bit, holds]

theorem bit_word (c : Option Bool) : bit (word 64 (bitsOf c)) = c := bit_wordOf c

theorem read_bitsOf [Enc.Injective α] (y : α) : read (bitsOf y) = some y := by
  have code : ∃ y' : α, bitsOf y' = bitsOf y := ⟨y, rfl⟩
  rw [read, dite_eq_left code, bitsOf_injective code.choose_spec]

/-- The empty message spells nothing. -/
theorem read_nil : (read [] : Option α) = none := dite_eq_right fun ⟨y, empty⟩ => by
  have length := length_bitsOf y
  rw [empty, List.length_nil] at length
  omega

theorem length_desk_le (log : List (BitVec 64 × BitVec 64)) : (pending log).2.length ≤ log.length := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    rw [pending]
    cases bit e.1 <;> cases bit e.2 <;> simp [ih]

section
variable {W : ℕ}

theorem bitsOf_of_read {l : List Bool} {y : α} (h : read l = some y) : bitsOf y = l := by
  unfold read at h
  split at h
  · exact Option.some.inj h ▸ Exists.choose_spec ‹_›
  · cases h

theorem read_eq_some [Enc.Injective α] {l : List Bool} {y : α} : read l = some y ↔ bitsOf y = l :=
  ⟨bitsOf_of_read, fun e => e ▸ read_bitsOf y⟩

theorem bit_eq_some {a : BitVec 64} {b : Bool} : bit a = some b ↔ Holds a (some b) := by
  unfold bit
  split_ifs with one zero
  · exact ⟨fun e => e ▸ one, fun h => one.unique h⟩
  · exact ⟨fun e => e ▸ zero, fun h => zero.unique h⟩
  · cases b <;> simp [*]

theorem leafCount_letter (y : Option Bool) : leafCount y ≤ 32 := by
  obtain _ | _ | _ := y <;> decide

theorem leafCount_heard (o : Option (Option Bool)) : leafCount o ≤ 8 := by
  obtain _ | _ | _ | _ := o <;> decide

theorem bit_of_heard {a : BitVec 64} {o : Option (Option Bool)}
    (h : ∀ y, o = some y ↔ Holds a y ∧ leafCount y ≤ 32) : bit a = o.join :=
  Option.ext fun b => by rw [bit_eq_some, Option.join_eq_some_iff, h, and_iff_left (leafCount_letter _)]

theorem join_readUp (a : BitVec 64) : (readUp 32 (bitList a) : Option (Option Bool)).join = bit a :=
  (bit_of_heard fun _ => by rw [readUp_eq_some, Holds, bitsOf_eq]).symm

/-! ## The law of an answer -/

theorem tsum_option {β : Type} (g : Option β → ℝ≥0∞) : ∑' o, g o = g none + ∑' y, g (some y) := by
  rw [ENNReal.tsum_eq_add_tsum_ite none, ← (Option.some_injective β).tsum_eq (by rintro (_ | _) <;> simp)]
  simp

theorem tsum_bits (g : List Bool → ℝ≥0∞) : ∑' l, g l = g [] + ∑' b, ∑' l, g (b :: l) := by
  let e : Option (Bool × List Bool) ≃ List Bool :=
    ⟨fun o => o.elim [] fun p => p.1 :: p.2, fun l => l.casesOn none fun b l => some (b, l),
      by rintro (_ | _) <;> rfl, by rintro (_ | _) <;> rfl⟩
  rw [← e.tsum_eq, tsum_option, ENNReal.tsum_prod']
  rfl

/-- The word that fetches a bit. -/
noncomputable abbrev fetch (W : ℕ) : BitVec W := word W (bitsOf (none : Option Bool))

section
variable {K : AnswerLaw 64} {tr : Transcript (oracleAndCoin 64)}

/-- The first call ends the message or returns its first bit. -/
theorem tsum_spells (H : List Bool → ℝ≥0∞) : ∑' l, answerProbability K tr l * H l = ∑' a, K tr (fetch 64) a *
    (bit a).elim (H []) fun b => ∑' l, answerProbability K (⟨some none, fetch 64, a⟩ :: tr) l * H (b :: l) := by
  simp only [tsum_bits fun l => answerProbability K tr l * H l, answerProbability, PMF.toOuterMeasure_apply,
    ← ENNReal.tsum_mul_right]
  simp only [ENNReal.tsum_comm (α := List Bool)]
  rw [ENNReal.tsum_comm, ← ENNReal.tsum_add]
  refine tsum_congr fun a => ?_
  obtain e | ⟨_ | _, e⟩ := Option.eq_none_or_eq_some (bit a) <;>
    simp [e, tsum_fintype, mul_assoc, ENNReal.tsum_mul_left]

variable (K) in
/-- The probability that the message has not ended after `n` calls. -/
@[expose] noncomputable def unended : ℕ → Transcript (oracleAndCoin 64) → ℝ≥0∞
  | 0, _ => 1
  | n + 1, tr => ∑' a, K tr (fetch 64) a * (bit a).elim 0 fun _ => unended n (⟨some none, fetch 64, a⟩ :: tr)

private theorem unended_add_le (n tr) :
    unended K n tr + ∑' l, answerProbability K tr l * (if l.length < n then 1 else 0) ≤ 1 := by
  induction n generalizing tr with
  | zero => simp [unended]
  | succ n ih =>
    rw [tsum_spells, unended, ← PMF.tsum_mul_add]
    refine PMF.tsum_mul_le fun a _ => ?_
    cases bit a
    · simp
    · simpa using ih _

/-- Finitely many messages have ended after some number of calls. -/
theorem unended_add_sum_le (s : Finset (List Bool)) :
    unended K (s.sup List.length + 1) tr + ∑ l ∈ s, answerProbability K tr l ≤ 1 := by
  refine (add_le_add_right ((Finset.sum_le_sum fun l mem => ?_).trans (ENNReal.sum_le_tsum s)) _).trans
    (unended_add_le ..)
  rw [ite_eq_left (Nat.lt_succ_of_le (Finset.le_sup mem)), mul_one]

theorem tsum_spells_le_one : ∑' l, answerProbability K tr l ≤ 1 :=
  ENNReal.tsum_eq_iSup_sum.trans_le (iSup_le fun s => le_add_self.trans (unended_add_sum_le s))

/-- What is read from the message has the law `μ`, if the strings of objects have their probabilities. -/
theorem tsum_spells_read_le [Enc.Injective α] {μ : PMF (Option α)}
    (law : ∀ y, answerProbability K tr (bitsOf y) = μ (some y)) (G : Option α → ℝ≥0∞) :
    ∑' l, answerProbability K tr l * G (read l) ≤ ∑' o, μ o * G o := by
  let other : Set (List Bool) := (Set.range (bitsOf : α → _))ᶜ
  have split (H : List Bool → ℝ≥0∞) : ∑' l, H l = ∑' l : other, H l + ∑' y : α, H (bitsOf y) := by
    have parts := Summable.tsum_add_tsum_compl (f := H) (s := Set.range (bitsOf : α → _)) ENNReal.summable
      ENNReal.summable
    rw [← parts, tsum_range H bitsOf_injective, add_comm]
  have unread (l : other) : read (α := α) l.1 = none :=
    Option.eq_none_iff_forall_ne_some.2 fun y e => l.2 ⟨y, bitsOf_of_read e⟩
  have objects : ∑' y, μ (some y) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top
    (le_add_self.trans_eq ((tsum_option μ).symm.trans μ.tsum_coe))
  have rest : ∑' l : other, answerProbability K tr l ≤ μ none := by
    refine ENNReal.le_of_add_le_add_right objects ?_
    rw [← tsum_option μ, μ.tsum_coe]
    simpa only [split (answerProbability K tr), law] using tsum_spells_le_one (K := K) (tr := tr)
  rw [split, tsum_option]
  simp only [unread, law, read_bitsOf, ENNReal.tsum_mul_right]
  exact add_le_add_left (mul_le_mul_left rest _) _

end

end

/-! ## A message is drawn bit by bit -/

section
variable (ν : PMF (List Bool)) (p : List Bool)

/-- The law of what follows `p` in a message of law `ν`. -/
noncomputable def next : PMF (Option Bool) := (ν.given {l | p <+: l}).map (·[p.length]?)

theorem mul_next (c : Option Bool) :
    ν.toOuterMeasure {l | p <+: l} * next ν p c = ν.toOuterMeasure {l | p <+: l ∧ l[p.length]? = c} := by
  rw [next, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  simp only [← PMF.ofReal_pr, ← ENNReal.ofReal_mul (PMF.pr_nonneg ..)]
  by_cases zero : ν.prob {l | p <+: l} = 0
  · rw [zero, zero_mul, le_antisymm (zero ▸ ν.pr_mono fun _ => And.left) (ν.pr_nonneg _)]
  · rw [PMF.given_of_pr_ne_zero zero, PMF.pr_filter, mul_div_cancel₀ _ zero]
    rfl

theorem prefix_and_none {l : List Bool} : p <+: l ∧ l[p.length]? = none ↔ l = p :=
  ⟨fun h => (h.1.eq_of_length_le (List.getElem?_eq_none_iff.1 h.2)).symm, by rintro rfl; simp⟩

theorem prefix_and_some {l : List Bool} {b} : p <+: l ∧ l[p.length]? = some b ↔ p ++ [b] <+: l := by
  constructor
  · rintro ⟨⟨_ | ⟨c, l⟩, rfl⟩, found⟩ <;> simp_all
  · rintro ⟨l, rfl⟩
    simp

variable {ν p} in
/-- What follows the beginning of a possible message leads to a possible message. -/
private theorem exists_of_next (live : ∃ l ∈ ν.support, p <+: l) {c} (possible : c ∈ (next ν p).support) :
    ∃ l ∈ ν.support, p <+: l ∧ l[p.length]? = c := by
  obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 possible
  obtain ⟨l₀, mem, begins⟩ := live
  exact ⟨l, PMF.mem_support_of_given hl, PMF.mem_of_given (A := {l | p <+: l}) (ν.pr_pos ⟨l₀, begins, mem⟩).ne' hl,
    rfl⟩

end

theorem log_cons {W : ℕ} (t : Transcript (oracleAndCoin W)) (q a) :
    (Transcript.base (⟨some none, q, a⟩ :: t)).log = (q, a) :: t.base.log := rfl

/-- The oracle on single words, and the coin. -/
abbrev ar : Arity (Adjoin (Adjoin Empty)) Empty := oracleAndCoin (64 * 1)

/-- The string of an answer; no answer is the empty message. -/
@[expose] def message {x : I} (o : Option (O x)) : List Bool := o.elim [] bitsOf

variable (L) in
/-- The laws of the message that answers the bits `s`, if the answers are `fit`. -/
@[expose] def messagesOf (fit : ∀ y, O y → Prop) (s : List Bool) : Set (PMF (List Bool)) :=
  {ρ | ∀ y, s = bitsOf y → ∃ μ ∈ L y, (∀ a, some a ∈ μ.support → fit y a) ∧ ρ = μ.map message}

variable (L u) in
/-- The same for answers of at most `u y` bits. -/
abbrev messages : List Bool → Set (PMF (List Bool)) := messagesOf L fun y a => bitSize a ≤ u y

/-! ## The oracle that speaks -/

section

/-- The exchanges up to the start of the message that is being fetched. -/
@[expose] noncomputable def opened : Transcript ar → Transcript ar
  | [] => []
  | e :: x => if (pending (Transcript.base (e :: x)).log).2 = [] then e :: x else opened x

theorem opened_eq {x : Transcript ar} (fresh : (pending x.base.log).2 = []) : opened x = x := by
  cases x
  exacts [rfl, ite_eq_left fresh]

theorem log_coin (x : Transcript ar) (q a) : (Transcript.base (⟨none, q, a⟩ :: x)).log = x.base.log := rfl

theorem desk_send {x : Transcript ar} {q : BitVec (64 * 1)} {b} (sends : bit q = some b) (a) :
    pending (Transcript.base (⟨some none, q, a⟩ :: x : Transcript ar)).log = ((pending x.base.log).1 ++ [b], []) := by
  rw [log_cons, pending, sends]
  rfl

theorem desk_fetch {x : Transcript ar} {q : BitVec (64 * 1)} (fetches : bit q = none) (c) :
    pending (Transcript.base (⟨some none, q, wordOf c⟩ :: x : Transcript ar)).log =
      c.elim ([], []) fun b => ((pending x.base.log).1, (pending x.base.log).2 ++ [b]) := by
  rw [log_cons, pending, fetches, bit_wordOf]
  rfl

theorem opened_coin {x : Transcript ar} (q a) (going : (pending x.base.log).2 ≠ []) :
    opened (⟨none, q, a⟩ :: x) = opened x := ite_eq_right going

theorem opened_fetch {x : Transcript ar} {q : BitVec (64 * 1)} (fetches : bit q = none) (b) :
    opened (⟨some none, q, wordOf (some b)⟩ :: x) = opened x :=
  ite_eq_right (by rw [desk_fetch fetches]; simp)

variable (ν : Transcript ar → PMF (List Bool))

/-- The message that begins after the exchanges `x` has the law `ν x`; a call that sends gets no bit. -/
@[expose] noncomputable def speaking : AnswerLaw (64 * 1) := fun x q =>
  (bit q).elim ((next (ν (opened x)) (pending x.base.log).2).map wordOf) fun _ => .pure (fetch _)

theorem mul_spells_speaking (x : Transcript ar) (l : List Bool) :
    (ν (opened x)).toOuterMeasure {l | (pending x.base.log).2 <+: l} * answerProbability (speaking ν) x l =
      ν (opened x) ((pending x.base.log).2 ++ l) := by
  have fetches : bit (wordOf none) = none := bit_wordOf none
  induction l generalizing x with
  | nil =>
    have ends : wordOf ⁻¹' {a | bit a = none} = {none} := by ext; simp [bit_wordOf]
    simp only [answerProbability, speaking, fetches, Option.elim, PMF.toOuterMeasure_map_apply, ends,
      PMF.toOuterMeasure_apply_singleton, mul_next, prefix_and_none, List.append_nil, Set.ofPred_eq_eq_singleton]
  | cons b l ih =>
    have later := ih (⟨some none, wordOf none, wordOf (some b)⟩ :: x)
    rw [opened_fetch fetches, desk_fetch fetches, Option.elim] at later
    rw [List.append_cons, ← show _ = _ from later, answerProbability, speaking, fetches, Option.elim, PMF.tsum_map_mul,
      tsum_eq_single (some b) fun c other => by simp [bit_wordOf, other], ← mul_assoc, mul_next]
    simp only [prefix_and_some, bit_wordOf, ite_true]

/-- The bits that were sent do not change while a message is fetched. -/
theorem desk_opened (x : Transcript ar) : (pending (opened x).base.log).1 = (pending x.base.log).1 := by
  induction x with
  | nil => rfl
  | cons e x ih =>
    rw [opened]
    split
    · rfl
    obtain ⟨_ | _ | ⟨⟨⟩⟩, q, a⟩ := e
    · exact ih
    rename_i going
    rw [log_cons, pending] at going ⊢
    revert going
    cases bit q <;> cases bit a <;> simp [ih]

/-- What has been fetched is the beginning of a possible message. -/
theorem live_speaking {x : Transcript ar} (possible : (speaking ν).law.chance x ≠ 0) :
    ∃ l ∈ (ν (opened x)).support, (pending x.base.log).2 <+: l := by
  have fresh (z) : ∃ l ∈ (ν z).support, [] <+: l := (ν z).support_nonempty.imp fun _ h => ⟨h, List.nil_prefix⟩
  induction x with
  | nil => exact fresh _
  | cons e x ih =>
    have earlier := ih (left_ne_zero_of_mul possible)
    obtain ⟨_ | _ | ⟨⟨⟩⟩, q, a⟩ := e
    · by_cases going : (pending (Transcript.base x).log).2 = []
      · exact log_coin x q a ▸ going ▸ fresh _
      · exact opened_coin q a going ▸ earlier
    obtain fetches | ⟨b, sends⟩ := Option.eq_none_or_eq_some (bit q)
    swap
    · exact desk_send sends a ▸ fresh _
    have drawn : a ∈ (speaking ν x q).support := right_ne_zero_of_mul possible
    rw [speaking, fetches] at drawn
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 drawn
    obtain ⟨l, mem, follows⟩ := exists_of_next earlier hc
    rw [desk_fetch fetches]
    obtain _ | b := c
    exacts [fresh _, ⟨l, (opened_fetch fetches b).symm ▸ mem, (prefix_and_some _).1 follows⟩]

variable {ν} [∀ x, Enc.Injective (O x)]

omit [Enc I] in
theorem read_message {x : I} (o : Option (O x)) : read (message o) = o := by
  cases o
  exacts [read_nil, read_bitsOf _]

/-- A message that ends is possible, and a bit that is fetched belongs to an answer that is `fit`. -/
private theorem fetched_speaking {fit} (lawful : ∀ x, ν x ∈ messagesOf L fit (pending x.base.log).1) {x : Transcript ar}
    (possible : (speaking ν).law.chance x ≠ 0) : ∀ e log y, e :: log <:+ x.base.log → bit e.1 = none →
      (pending log).1 = bitsOf y → (bit e.2).elim (∃ μ ∈ L y, read (pending log).2 ∈ μ.support)
        fun _ => ∃ a, fit y a ∧ (pending log).2.length < bitSize a := by
  induction x with
  | nil => exact fun _ _ _ last => by simp [Transcript.base, Transcript.log] at last
  | cons e x ih =>
    have earlier := left_ne_zero_of_mul possible
    obtain ⟨_ | _ | ⟨⟨⟩⟩, q, a⟩ := e
    · exact ih earlier
    intro e log y last fetches asked
    obtain same | before := List.suffix_cons_iff.1 (log_cons .. ▸ last :)
    swap
    · exact ih earlier e log y before fetches asked
    obtain ⟨rfl, rfl⟩ := List.cons.inj same
    have drawn : a ∈ (speaking ν x q).support := right_ne_zero_of_mul possible
    rw [speaking, show bit q = none from fetches] at drawn
    obtain ⟨c, hc, rfl⟩ := (PMF.mem_support_map_iff ..).1 drawn
    obtain ⟨l, mem, follows⟩ := exists_of_next (live_speaking ν earlier) hc
    obtain ⟨μ, law, short, same⟩ := lawful (opened x) y ((desk_opened x).trans asked)
    obtain ⟨o, ho, rfl⟩ := (PMF.mem_support_map_iff ..).1 (same ▸ mem)
    rw [bit_wordOf]
    obtain _ | b := c
    · exact ⟨μ, law, (prefix_and_none _).1 follows ▸ (read_message o).symm ▸ ho⟩
    have long := ((prefix_and_some _).1 follows).length_le
    obtain _ | z := o
    · simp [message] at long
    · exact ⟨z, short z ho, Nat.lt_of_succ_le (List.length_append ▸ long :)⟩

theorem kept_speaking (lawful : ∀ x, ν x ∈ messages L u (pending x.base.log).1) {x : Transcript ar}
    (possible : (speaking ν).law.chance x ≠ 0) : AnswersFit L u x.base.log := fun e log y last fetches asked => by
  have fetched := fetched_speaking lawful possible e log y last fetches asked
  revert fetched
  cases bit e.2
  exacts [id, fun ⟨_, short, lt⟩ => lt.trans_le short]

theorem speaks_speaking {fit} (lawful : ∀ x, ν x ∈ messagesOf L fit (pending x.base.log).1) :
    AnswersByLetters (speaking ν) L := by
  refine ⟨fun x possible => ⟨x.base.log.length, fun e log y last fetches asked => ?_⟩, fun x y now => ?_⟩
  · have kept := fetched_speaking lawful possible e log y last fetches asked
    revert kept
    cases bit e.2
    exacts [id, fun _ => (length_desk_le log).trans_lt last.length_le]
  have all : (ν x).toOuterMeasure {l | [] <+: l} = 1 :=
    (PMF.toOuterMeasure_apply_eq_one_iff ..).2 fun _ _ => List.nil_prefix
  have spelt l : answerProbability (speaking ν) x l = ν x l := by
    simpa only [opened_eq (congrArg Prod.snd now), now, all, one_mul, List.nil_append] using mul_spells_speaking ν x l
  obtain ⟨μ, law, -, same⟩ := lawful x y (congrArg Prod.fst now)
  refine ⟨by simp only [spelt, PMF.tsum_coe], μ, law, fun z => ?_⟩
  rw [spelt, same]
  exact μ.map_apply_of_injective (Function.LeftInverse.injective read_message) (some z)

end

/-- If every query has an answer, the machine has an oracle that gives such answers bit by bit, and its messages are not
longer than the answers. -/
theorem exists_speaks [Enc.Injective I] [∀ x, Enc.Injective (O x)] (L : OracleClass I O) [total : L.Total] :
    ∃ K : AnswerLaw (64 * 1),
      AnswersByLetters K L ∧ ∀ u : I → ℕ, (∀ x, ∀ μ ∈ L x, ∀ y, some y ∈ μ.support → bitSize y ≤ u x) →
      ∀ t, K.law.chance t ≠ 0 → AnswersFit L u t.base.log := by
  choose μ mem using total.nonempty
  let ν (z : Transcript ar) : PMF (List Bool) :=
    (read (pending z.base.log).1).elim (.pure []) fun x => (μ x).map message
  have lawful {fit} (fits : ∀ x, ∀ y, some y ∈ (μ x).support → fit x y) (z) :
      ν z ∈ messagesOf L fit (pending z.base.log).1 := fun x spelt =>
    ⟨μ x, mem x, fits x, by simp only [ν, spelt, read_bitsOf, Option.elim_some]⟩
  exact ⟨speaking ν, speaks_speaking (lawful (fit := ⊤) fun _ _ _ => trivial),
    fun u short _ => kept_speaking (lawful fun x => short x _ (mem x))⟩

theorem AnswersFit.mono {u : I → ℕ} {L' : OracleClass I O} {log : List (BitVec 64 × BitVec 64)}
    (h : AnswersFit L u log) (le : ∀ q, L q ⊆ L' q) : AnswersFit L' u log := fun e earlier q last fetch asked => by
  have kept := h e earlier q last fetch asked
  revert kept
  cases bit e.2
  exacts [fun ⟨μ, mem, possible⟩ => ⟨μ, le q mem, possible⟩, id]

theorem AnswersByLetters.mono {K : AnswerLaw 64} {L' : OracleClass I O} (h : AnswersByLetters K L)
    (le : ∀ q, L q ⊆ L' q) : AnswersByLetters K L' :=
  ⟨fun t possible => (h.1 t possible).imp fun _ kept => kept.mono le,
    fun t x now => (h.2 t x now).imp_right fun ⟨μ, mem, law⟩ => ⟨μ, le x mem, law⟩⟩

/-- If all answers are allowed, all exchanges are kept. -/
theorem kept_univ (log : List (BitVec 64 × BitVec 64)) :
    AnswersFit (I := I) (O := O) (fun _ => .univ) (fun _ => log.length) log := by
  intro e earlier x last _ _
  cases bit e.2
  · exact ⟨.pure _, trivial, (PMF.mem_support_pure_iff ..).2 rfl⟩
  · exact (length_desk_le earlier).trans_lt last.length_le

end Letter

/-- What is found without coins is found. -/
theorem BitwiseOracleProgram.Finds.meets {I α γ : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] [Enc α] [Enc γ]
    {P : BitwiseOracleProgram} {x : α} {L : OracleClass I O} {p : ℝ} {good : γ → Prop} (finds : P.Finds x L p good) :
    P.Meets x L p good := finds.imp_right fun finds K speaks =>
  (finds K speaks).trans (iSup_mono fun _ => OracleLaw.mean_mono fun r => by split_ifs <;> simp_all)

end QL.Common
