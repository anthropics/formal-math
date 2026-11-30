/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Close.Long.Reply
public import QL.Close.Long.Hosted
import QL.Run.Long.Rules.Shared
import QL.Run.Long.Library.Lists.Tables
import QL.Data.Basic.Prefix

/-! # A text that makes two kinds of long calls; the choice between two given programs -/

public section

open scoped ENNReal

namespace QL

open QL.BinaryTree Alg Tape Crypto
open Machine (roundsAt eventsOf)

/-- Calls of two kinds. -/
abbrev Tape.twoSig (α β α' β' : Type) : Interface := (noInterface ⊞ progSig α β) ⊞ progSig α' β'

section Text

variable {Ω α β α' β' γ : Type} {ar : Arity Ω Empty} [Enc α] [Enc β] [Enc α'] [Enc β'] {X : Outside ar.qsig}
  {p : (twoSig α β α' β').Query → ℕ} {ans : AllowedAnswers (twoSig α β α' β')} {t : Alg (twoSig α β α' β') γ}
  {seen : α × UnaryNumber → β → Transcript ar → Prop} {seen' : α' × UnaryNumber → β' → Transcript ar → Prop}

variable (X p ans t seen seen') in
/-- On every query `q` of `t` the outside gives an allowed answer in time `p q`, with exchanges as `seen`, `seen'`
say. -/
structure Tape.BothFetched : Prop where
  first : ∀ q : α × UnaryNumber, t.Asked ans (.inl (.inr q)) → Fetched (β := β) X (p (.inl (.inr q))) false q
    (ans (.inl (.inr q))) fun y es => seen q y (Comp.Trace.exchanges es)
  second : ∀ q : α' × UnaryNumber, t.Asked ans (.inr q) → Fetched (β := β') X (p (.inr q)) true q (ans (.inr q))
    fun y es => seen' q y (Comp.Trace.exchanges es)

variable (seen seen') in
/-- The exchanges of the calls are seen. -/
@[expose] def Tape.bothSeen : Display (twoSig α β α' β') (Sight ar) := .onMachine
  (Sum.rec (Sum.rec (fun e => e.elim) fun q => exchanged (seen q)) fun q => exchanged (seen' q))

/-- The calls go to the outside, each with its kind. -/
private noncomputable def serve : ∀ q, Alg (rawSig (twoSig α β α' β').Query) ((twoSig α β α' β').Answer q) :=
  Sum.rec (Sum.rec (fun e => e.elim) fun q => progServe (.inl (.inr q)) false β q) fun q => progServe (.inr q) true β' q

/-- The answer from the outside begins with an allowed answer. -/
private def written (ans : AllowedAnswers (twoSig α β α' β')) : (twoSig α β α' β').Query → List Bool → Prop :=
  Sum.elim (progAnswers fun q => ans (.inl q)) fun q => StartsWith (β := β') (ans (.inr q))

variable [Enc.Injective β] [Enc.Injective β']

private theorem sure_serve : ∀ q, (serve q).Sure (rawAns (written ans)) (ans q)
  | .inl (.inr _) => sure_progServe (β := β) fun _ h => h
  | .inr _ => sure_progServe (β := β') fun _ h => h

/-- What the calls are worth; their time is counted `u` times. -/
private theorem Tape.BothFetched.worth (h : BothFetched X p ans t seen seen') (u : ℕ) (τ : ℝ≥0∞) :
    Worth (X.stretch u) (worst _) τ ans t serve (rawAns (written ans)) 1100
      ((Laws.on ans).fn (τ • fun q => ((u * p q : ℕ) : ℝ≥0∞))).toT := by
  refine ⟨(good_on ..).toT, rawVal _ (worst _) τ ⊤ (written ans), good_rawVal good_worst, le_rawVal good_worst,
    fun x le q o f ⟨⟩ => ?_⟩
  have allowed (a) (fits : ans q a) : f a () ≤ ⨆ μ ∈ Laws.on ans q, ∑' a, μ a * f a () :=
    (zero_add _).ge.trans ((Laws.le_fn_on (p := 0) (f := (f · ())) fits).trans_eq (zero_add _))
  obtain (e | q) | q := q
  · exact e.elim
  · exact (((h.first q o).stretch u).wp_le (good := written ans) (g := .inl (.inr q)) rfl good_worst le f
      ()).trans (add_le_add_right (add_le_add_right ((h.first q o).worst_le allowed) _) _)
  · exact (((h.second q o).stretch u).wp_le (good := written ans) (g := .inr q) rfl good_worst le f ()).trans
      (add_le_add_right (add_le_add_right ((h.second q o).worst_le allowed) _) _)

private theorem Tape.BothFetched.displays (h : BothFetched X p ans t seen seen') :
    Displays ⊤ (bothSeen seen seen') ans X t serve (rawAns (written ans)) 1100 := by
  refine ⟨Machine.closed_onMachine ?_, rfl, fun N goal _ => ?_⟩
  · rintro ((e | q) | q)
    exacts [e.elim, Machine.closed_once _, Machine.closed_once _]
  refine @Repays.mk _ _ _ _ _ _ _ _ _ _ _ _ _ (_) Display.good_fn ⟨rawVal _ _ 0 ⊤ (written ans),
    good_rawVal good_logging, le_rawVal good_logging, fun x _ => ?_⟩
  have shown {γ : Type} {seen : γ → Transcript ar → Prop} {y p} {l : List (Sight ar)}
      (heard : ∃ es : Comp.Trace ar.qsig, seen y (Comp.Trace.exchanges es) ∧
        eventsOf 0 p = (Comp.Trace.exchanges es).map .call)
      (events : l.map (·.1) = eventsOf 0 p) : (exchanged seen).framed l (some y) :=
    have ⟨_, related, calls⟩ := heard
    ⟨[], l, rfl, Machine.idle_nil, .inr ⟨y, ⟨_, related, events.trans calls⟩, fun _ e => (Option.some.inj e).symm⟩⟩
  rintro ((e | q) | q) o f μ
  · exact e.elim
  · exact (h.first q o).loud.logged_le (good := written ans) (g := .inl (.inr q)) rfl
      (fun _ _ _ _ _ => shown) x f μ
  · exact (h.second q o).loud.logged_le (good := written ans) (g := .inr q) rfl (fun _ _ _ _ _ => shown) x f μ

end Text

/-- Closing with two kinds of calls, which take `Q` steps in all: the program executes the text. -/
theorem Paced.exists_both {ι : Type} {α β α₁ β₁ α₂ β₂ : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)] [∀ i, Enc (α₁ i)]
    [∀ i, Enc (β₁ i)] [∀ i, Enc (α₂ i)] [∀ i, Enc (β₂ i)] [∀ i, Enc.Injective (β₁ i)] [∀ i, Enc.Injective (β₂ i)]
    {x : ∀ i, α i} {sz T : ι → ℕ} {M : ι → ℕ∞} {ans : ∀ i, AllowedAnswers (twoSig (α₁ i) (β₁ i) (α₂ i) (β₂ i))}
    {t : ∀ i, Alg (twoSig (α₁ i) (β₁ i) (α₂ i) (β₂ i)) (β i)} (h : Paced (bare sz) (fun i => [enc (x i)]) T M ans t)
    (input : Fit (bare sz) (fun i => T i) fun i => leafCount (x i)) :
    ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ i (Ω : Type) [DecidableEq Ω] (ar : Arity Ω Empty) (X : Outside ar.qsig) (xc : Ext Ω)
      (a Q S : ℕ) p seen seen', (∀ o, ar.price o ≤ 1) → Lends xc X S → (∀ b, (xc b).Classical) →
      (xc false).length + (xc true).length ≤ 500 + a → (∀ b q n, X.ok b q n → X.time b q n ≤ Q) →
      BothFetched X p (ans i) (t i) seen seen' → (t i).total (ans i) p ≤ Q →
      TimeWithOracles ar (s.prog xc) (x i) ((T i + Q + a + 1) * (sz i + 2) ^ C : ℕ)
        (space := ((T i + Q + S + a + 1) * (sz i + 2) ^ C : ℕ)) ((t i).Out (ans i)) ∧
      BehavesOn ⊤ (s.prog xc) (x i) ((t i).Shown (bothSeen seen seen')) := by
  obtain ⟨u, n, big, time, costed⟩ := h
  obtain ⟨s, c, H⟩ := big.exists_served (rans := fun i => rawAns (written (ans i))) (serve := fun _ => serve)
    (.const 1100)
    (.add (.add .none (.prog false fun _ _ _ _ h => ⟨(And.left h).le, (And.right h).imp fun _ h => h.2⟩))
      (.prog true fun _ _ _ _ h => ⟨(And.left h).le, (And.right h).imp fun _ h => h.2⟩)) fun i q _ => sure_serve q
  obtain ⟨C, bound⟩ := exists_hostBound time input c
  refine ⟨s, C, fun i Ω _ ar X xc a Q S p seen seen' price lends classical code fast fetched calls => ?_⟩
  replace fetched : BothFetched X p (ans i) (u i) seen seen' :=
    ⟨fun q o => fetched.first q ((costed i).mimics.asked.1 o), fun q o => fetched.second q ((costed i).mimics.asked.1
        o)⟩
  obtain ⟨ρ, r, room, rates, valued, performs⟩ := H i _ ar X xc a (n i) (n i + Q) S 0 (fun q => p q) lends code
    (fun b q m ok => le_add_left (fast b q m ok)) (by simp) (by simpa [Pi.zero_def] using fetched.worth 0 1)
    (.inr (costed i).events)
  have priced := valued _ (.on _) good_worst fun τ => by simpa [Outside.stretch_one] using fetched.worth 1 τ
  have total : (u i).wp ((Laws.on (ans i)).fn fun q => 1 + p q) 1 0 ≤ (n i + Q : ℕ) :=
    (wp_le_events_add (p := p) fun _ => le_rfl).trans (by
      grw [(costed i).events, (costed i).mimics.total, calls, Nat.cast_add])
  have run := (priced.time (fun _ _ h => h) rates.round_le (fun _ => le_rfl) total).timeWith
    (s.classical_prog classical) price (wt_length_wordsOf_le _)
  obtain ⟨steps, space⟩ := bound i Q a S
  exact ⟨run.mono (Nat.cast_le.2 ((rates.time_le _).trans steps)) (Nat.cast_le.2 (rates.space.trans space))
    fun _ => (costed i).out.1, performs ⊤ _ fetched.displays _ (costed i).mimics⟩

/-! ## The choice between two programs -/

section Either

variable {α β : Type} [Enc α] [Enc β]

/-- The program number `k` is called on `q`. -/
private def pick (β : Type) (q : α × UnaryNumber) : Bool → Alg (twoSig α β α β) β
  | false => (ask (S := noInterface ⊞ progSig α β) (.inr q)).inl
  | true => ask (S := twoSig α β α β) (.inr q)

/-- Both programs write outputs that are `ok` and fit into the words that are asked for. -/
private abbrev fitting (ok : β → Prop) : AllowedAnswers (twoSig α β α β) :=
  let fits (q : α × UnaryNumber) (y : β) := ok y ∧ bitSize y < 64 * q.2.n
  AllowedAnswers.add (AllowedAnswers.add ⊤ fits) fits

/-- The number of the program is read, and the program is called. -/
private theorem paced_pick : Paced (bare fun _ : (Bool × α × UnaryNumber) × (β → Prop) => 0) (fun i => [enc i.1])
    (fun i => leafCount i.1) (fun _ => ⊤) (fun i => fitting i.2) fun i => pick β i.1.2 i.1.1 := by
  let ι := (Bool × α × UnaryNumber) × (β → Prop)
  have input : Lng (bare fun _ : ι => 0) (fun i => [enc i.1]) (fun i => leafCount i.1) (fun _ => ⊤) (·.1) :=
    .var .refl .top
  have short (z : Bool × α × UnaryNumber) (y : β) (fits : bitSize y < 64 * z.2.2.n) :
      leafCount y ≤ 64 * leafCount z := by
    have words : z.2.2.n ≤ leafCount z.1 + (leafCount z.2.1 + (ofUnary z.2.2.n).size) := by rw [size_ofUnary]; omega
    exact (leafCount_le_length_bitsOf y).trans (fits.le.trans (Nat.mul_le_mul_left 64 words))
  refine .load (f := fun (i : ι) k => pick β i.1.2 k) input.fst
    ((PBd.const 3).of_le fun i => by cases i.1.1 <;> decide) ?_
  refine .boolSplit (Γ := (bare fun _ : ι => 0).ext (fun _ => Bool) fun i k => k = i.1.1)
    (F := fun p k => pick β p.1.1.2 k) .var ?_ (.inl ?_)
  all_goals
    exact .call (input.snd.weaken (α := fun _ => Bool)).weakenSub
      (.of_fit (Fit.refl.mul (.const 64)) fun _ y o => short _ y o.2) .top

/-- Closing: one program that runs, on the input `(k, x, n)`, the given program number `k` on `x`; its output has less
than `n` words. -/
theorem Tape.exists_either [Enc.Injective β] : ∃ᵈ (s : Tape.Source) (C : ℕ), ∀ (A : Bool → Prog Empty Empty)
    (z : Bool × α × UnaryNumber) (T S : ℕ) (ok : β → Prop),
      DeterministicTime (A z.1) z.2.1 T (space := S) (fun y => ok y ∧ bitSize y < 64 * z.2.2.n) →
    let N : ℕ := (T + S + bitSize z + (A false).length + (A true).length + 1) * 2 ^ C
    DeterministicTime (s.either A) z N ok := by
  obtain ⟨s, C, H⟩ := (paced_pick (α := α) (β := β)).exists_both .refl
  refine ⟨s, C + 5, fun A ⟨k, q⟩ T S ok h => ?_⟩
  let given b := given (A b) noOracle T S (fun _ => .done []) False
  let X : Outside noOracle :=
    ⟨fun b => (given b).run true, fun b => (given b).ok true, fun b => (given b).time true, fun _ => .done ()⟩
  have run : Reply .empty (A k) q T S fun y _ => (ok y ∧ bitSize y < 64 * q.2.n) ∧ True :=
    TimeWithOracles.returns (h.mono le_rfl le_rfl fun _ hy => ⟨⟨hy, trivial⟩, lt_words hy.2 true⟩)
  have fetched : BothFetched (ar := .empty) X (fun _ => T) (fitting ok) (pick β q k) ⊤ ⊤ := by
    cases k <;> constructor <;> rintro _ ⟨⟩ <;> exact { run.fetched le_rfl with }
  have code : (closedC (A false).tame : Asm.Code Empty Empty).length + (closedC (A true).tame : Asm.Code Empty
      Empty).length ≤
      500 + ((A false).length + (A true).length + 28) := by
    have short b := (runsGuest_closedC.length _).trans (Nat.add_le_add_left (A b).length_tame_le _)
    have := add_le_add (short false) (short true)
    omega
  have short : leafCount (k, q) ≤ bitSize (k, q) := leafCount_le_length_bitsOf _
  have bound : (leafCount (k, q) + T + S + ((A false).length + (A true).length + 28) + 1) * 2 ^ C ≤
      (T + S + bitSize (k, q) + (A false).length + (A true).length + 1) * 2 ^ (C + 5) := by
    rw [pow_add, mul_comm (2 ^ C), ← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  refine (H ((k, q), ok) _ .empty X (fun b => closedC (A b).tame) _ T S _ _ _ nofun
    (runsGuest_closedC.lends fun b _ _ (ok : (given b).ok true _ _) => (returns_given ok).tame)
    (fun b => runsGuest_closedC.classical _ (A b).classical_tame) code
    (fun b _ _ (ok : (given b).ok true _ _) => time_given true _ _ ok) fetched
    (by cases k <;> exact total_ask_le _)).1.mono (Nat.cast_le.2 (le_trans ?_ bound)) (Nat.cast_le.2 bound)
        fun y out => ?_
  · exact Nat.mul_le_mul_right _ (by dsimp only; omega)
  · cases k <;> exact And.left out

end Either

end QL
