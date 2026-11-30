/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Built.Universal.Composition.Calls
import QL.Quantum.Uniform.Calls.QTrial
import QL.Given.Interp.Passage
import QL.Text.Alg.Law.Chance
import QL.Prob.Uniform.Coins
import QL.Close.Words.Asked
import Batteries.Data.BitVec.Lemmas
import QL.Prob.Test.Planted
import QL.Quantum.Built.Universal.Unitary
public import QL.P03.Composition.Requests
public import QL.Given.Programs.Basic
public import QL.Run.Party.Texts.Coined

/-! # P03 Fact 2.2 and its variant for an arbitrary program with calls

The program is interpreted, its states are recorded, and its queries are read as requests. A request is made if it is
well formed, has size at most `T` and keeps to a list of the calls (their directions in a dry run, or their number).
Other requests have probability zero. -/

public section

namespace QL.P03

open Crypto QL.Common Alg Cryptography ProgramTable
open scoped ENNReal

variable {G : Type} [Gates G] [Enc G] [Enc.Injective G] {E : HEnv}

theorem map_reading_apply {n : ℕ} {γ : Type} [Enc γ] [Enc.Injective γ] (ν : PMF (Fin n → Bool)) (y : γ) :
    (ν.map fun r => (reading (.ofFn r) : Option γ)) (some y) = spells ν y := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact congrArg _ (Set.ext fun _ => reading_eq_some)

section
variable {a o B W : ℕ} {α : Type} {job : Request G → HJob}

/-- The word that begins with the outcome, if it fits. -/
private abbrev fit (W : ℕ) (l : List Bool) : BitVec W := writeAns W (some l)

private theorem holds_fit {l y : List Bool} (h : (bitsOf y).length ≤ W) : Holds (fit W l) y ↔ l = y :=
  holds_writeAns.trans ((and_iff_right h).trans Option.some_inj)

/-- The oracle `K` writes the answers to requests, which have the laws `ν`. -/
private abbrev Writes (ν : Request G → PMF (List Bool)) (K : BitVec W → PMF (BitVec W)) : Prop :=
  ∀ q T, IsQuery q T → K q = (ν T).map (fit W)

/-- Such an oracle. -/
private noncomputable def reply (ν : Request G → PMF (List Bool)) (q : BitVec W) : PMF (BitVec W) :=
  (ν (readQuery q)).map (fit W)

variable {ν : Request G → PMF (List Bool)} {K : BitVec W → PMF (BitVec W)}

private theorem writes_reply : Writes (W := W) ν (reply ν) := fun _ _ hq => hq.read ▸ rfl

omit [Enc.Injective G] in
private theorem Writes.obeys {L : OracleClass (Request G) fun _ => List Bool} (h : Writes ν K)
    (mem : ∀ T, (ν T).map some ∈ L T) : Obeys (fun (_ : Transcript (oracleAndCoin W)) => K) L := fun _ q T hq => by
  refine ⟨_, mem T, fun y hy => ?_⟩
  beta_reduce
  rw [h q T hq, PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact congrArg _ (Set.ext fun l => (holds_fit hy).trans Option.some_inj.symm)

/-- Not vacuous: the laws and the oracle of which `Generates` speaks exist. -/
theorem exists_writing (E : HEnv) [Gates.Matrices G] [Gates.Lawful G] [Spelling G] [Spelling.Sound G E] [HMode] [Phase]
    [Hosts G] {V : QuantumCircuit G} (hV : V.WellFormed) :
    ∃ (ν : Request G → PMF (List Bool)) (K : BitVec W → PMF (BitVec W)),
      (∀ T, (ν T).map some ∈ serving V ⊤ V.law T) ∧
        ∀ q T, IsQuery q T → K q = (ν T).map (writeAns _ <| some ·) :=
  ⟨Request.law (V.box hV V.blank E), _, Request.law_mem hV, writes_reply⟩

/-! ## A text that makes the requests of a party and keeps to a list -/

section
variable {β : Type} {ok : Request G → Prop} {f : Request G → List Bool} {out : α → β} {s : List Bool}

variable (G) in
/-- Requests, which are answered by bit strings. -/
private abbrev reqSig : Interface := ⟨Request G, fun _ => List Bool⟩

open Classical in
variable (ok f) in
/-- The word is read as a request, which is made if it is `ok` and what is left of the list begins with its part. -/
private noncomputable def check (q : BitVec W) (s : List Bool) : Text (reqSig G) (BitVec W × List Bool) :=
  if ok (readQuery q) ∧ f (readQuery q) <+: s then
    (Process.put (S := reqSig G) (readQuery q)).bind fun l => .ret (fit W l, s.drop (f (readQuery q)).length)
  else .ret (0, s)

variable (ok f out) in
/-- The text that keeps to the list `s`. -/
private noncomputable def along (t : Text (wordSig W) α) (s : List Bool) : Alg (runSig G) β :=
  ((t.served (check ok f) s).bind fun r => .ret (out r.1)).text.subst Process.noting

open Classical in
private theorem along_put (q : BitVec W) (k : BitVec W → Text (wordSig W) α) :
    along ok f out (.ask (S := wordSig W ⊞ markSig) (.inl q) k) s =
      if ok (readQuery q) ∧ f (readQuery q) <+: s then (ask (S := runSig G) (.inr (readQuery q))).bind fun l =>
        along ok f out (k (fit W l)) (s.drop (f (readQuery q)).length) else along ok f out (k 0) s := by
  simp only [along, Process.served, Process.simulate, check]
  split <;> rfl

private theorem along_coin (k : Bool → Text (wordSig W) α) : along ok f out (.draw fair k) s =
    (ask (S := runSig G) (.inl 1)).bind fun ω : Fin 1 → Bool => along ok f out (k (ω 0)) s :=
  congrArg (subst Process.noting) (Process.text_draw _)

variable {t : Text (wordSig W) α} {n : ℕ} (fair : t.Fair ⊤ n)

include fair in
/-- The requests are `ok`, and their parts are not longer than the list. -/
private theorem costs_along {ans} :
    Costs (S := runSig G) ans (Sum.elim ⊤ ok) (Sum.elim 0 fun R => (f R).length) 0 (along ok f out t s) s.length ⊤ := by
  induction fair generalizing s with
  | ret => exact .pure trivial
  | coin _ ih =>
    rw [along_coin]
    exact ((Spends.call trivial).bind fun _ _ => ih _).le (zero_add _).le
  | @ask _ q _ _ ih =>
    obtain q | v := q
    · rw [along_put]
      split
      next passes => exact ((Spends.call passes.1).bind fun _ _ => ih _ trivial).le (by simp [passes.2.length_le])
      next => exact ih _ trivial
    · have record : Costs (S := runSig G) ans (Sum.elim ⊤ ok) (Sum.elim 0 fun R => (f R).length) 0 (note v) 0 ⊤ :=
        ⟨⟨fun _ _ => trivial, nofun⟩, zero_le⟩
      exact (record.tick.bind fun _ _ => ih () trivial).le (zero_add _).le

include fair in
/-- The calls in the jobs have the directions in the list. -/
private theorem flags_along {mark : Bool → Bool} (flags : ∀ R, (job R).gates.flags.map mark = f R) {H y}
    (T : ((along ok f out t s).subst (runner job o).run).Shown (.aloud holeAns) H y) :
    ((Hole.flagsOf H).map mark).Sublist s := by
  have bind {Y : Type} {J : HJob} {read : List Bool → Y} {k : Y → Alg _ β} {s H y}
      (T : ((J.run read).bind k).Shown (.aloud holeAns) H y)
      (later : ∀ r H y, (k r).Shown (.aloud holeAns) H y → ((Hole.flagsOf H).map mark).Sublist s) :
      ((Hole.flagsOf H).map mark).Sublist (J.gates.flags.map mark ++ s) := by
    have run {H y} (T : (J.run read).Shown (.aloud holeAns) H y) : (Hole.flagsOf H).Sublist J.gates.flags := by
      obtain ⟨⟨rfl, -⟩ | ⟨_, rfl, -⟩, -⟩ | ⟨_, _, _, ⟨-, ⟨⟩⟩ | ⟨_, rfl, -⟩, ⟨rfl, -⟩, rfl⟩ := T <;> simp [Hole.flagsOf]
    obtain ⟨T, -⟩ | ⟨_, r, _, T, T', rfl⟩ := T
    · exact ((run T).map mark).trans (List.sublist_append_left ..)
    · rw [Hole.flagsOf, List.filterMap_append, List.flatMap_append, List.map_append]
      exact ((run T).map mark).append (later r _ _ T')
  induction fair generalizing s H y with
  | ret => exact T.1 ▸ List.nil_sublist _
  | coin _ ih =>
    rw [along_coin] at T
    have toss := bind (J := .ofJob (coinJob 1)) T fun _ _ _ => ih _
    rwa [List.length_eq_zero_iff.1 (HJob.calls_ofJob (coinJob 1))] at toss
  | @ask _ q _ _ ih =>
    obtain q | v := q
    · rw [along_put] at T
      split at T
      next passes =>
        have call := bind (J := job _) T fun _ _ _ => ih _ trivial
        rwa [flags, List.prefix_iff_eq_append.1 passes.2] at call
      next => exact ih _ trivial T
    · have record {H y} (T : (tick.bind fun _ => note v).Shown (.aloud holeAns) H y) : Hole.flagsOf H = [] := by
        obtain ⟨T, -⟩ | ⟨_, _, _, T, ⟨rfl, -⟩ | rfl, rfl⟩ := T <;> rw [shown_tick T] <;> rfl
      obtain ⟨T, -⟩ | ⟨_, _, _, T, T', rfl⟩ := T
      · exact record T ▸ List.nil_sublist _
      · rw [Hole.flagsOf, List.filterMap_append, List.flatMap_append, ← Hole.flagsOf, record T]
        exact ih () trivial T'

variable (K ok f) in
/-- With the oracle `K` the queries spell requests that are `ok`, and the list is never left. -/
private def Keeps (t : Process (wordSig W) α) (s : List Bool) : Prop :=
  ∀ l q, t.Next (fun q (a : BitVec W) => a ∈ (K q).support) l (.inl q) →
    (IsQuery q (readQuery q : Request G) ∧ ok (readQuery q)) ∧ (l.map (·.1) ++ [q]).flatMap (f <| readQuery ·) <+: s

private theorem Keeps.ask {q} {k : BitVec W → Process (wordSig W) α} (h : Keeps K ok f (.ask q k) s) :
    IsQuery q (readQuery q : Request G) ∧ (ok (readQuery q) ∧ f (readQuery q) <+: s) ∧
      ∀ r ∈ (K q).support, Keeps K ok f (k r) (s.drop (f (readQuery q)).length) := by
  obtain ⟨⟨spells, fits⟩, first⟩ := h [] q (.inl ⟨rfl, rfl⟩)
  obtain ⟨s, rfl⟩ : f (readQuery q) <+: s := by simpa using first
  exact ⟨spells, ⟨fits, List.prefix_append ..⟩, fun r hr l q' o =>
    (h (⟨q, r⟩ :: l) q' (.inr ⟨r, l, hr, rfl, o⟩)).imp_right (by simp)⟩

private theorem Keeps.coin {k : Bool → Process (wordSig W) α} (h : Keeps K ok f (.draw Cryptography.fair k) s) (b) :
    Keeps K ok f (k b) s := fun l q o => h l q ⟨b, mem_support_fair b, o⟩

include fair in
/-- The check is always passed, so that the text has the law of the party. -/
private theorem Keeps.dist (h : Keeps K ok f t.party s) (writes : Writes ν K) :
    (along ok f out t s).Dist (.one (S := runSig G) (besideBits ν)) ((t.party.call K).map out) ∧
      (onWords (writeAns W <| some ·) (along ok f out t s)).Dist (.one (S := runSig G) (besideBits ν))
        ((t.party.run (logger fun _ => K) []).map fun z => some (out z.1, z.2)) := by
  unfold onWords
  generalize ([] : Log W) = l
  induction fair generalizing l s with
  | ret => exact ⟨(Law.pure _).congr (PMF.pure_map ..).symm, (Law.pure _).congr (by simp [PMF.pure_map])⟩
  | coin _ ih =>
    have toss := Law.ask (S := runSig G) (L := .one (besideBits ν)) (q := .inl 1) rfl
    rw [along_coin, Process.party_draw, Process.call_draw, Process.run_draw, ← Process.map_flip]
    simp only [PMF.bind_map, PMF.map_bind]
    exact ⟨toss.bind fun ω _ => (ih _ (h.coin _) l).1, fun F => (toss.bind fun ω _ => (ih (ω 0) (h.coin _) l).2) F⟩
  | @ask _ q k _ ih =>
    obtain q | v := q
    · obtain ⟨spells, passes, later⟩ := Keeps.ask (k := fun r => (k r).party) h
      have asked := Law.ask (S := runSig G) (L := .one (besideBits ν)) (q := .inr (readQuery q)) rfl
      have rest b (hb : b ∈ (ν (readQuery q)).support) := ih (fit W b) trivial
        (later _ (writes q _ spells ▸ (PMF.mem_support_map_iff ..).2 ⟨b, hb, rfl⟩))
        ((word W (bitsOf (readQuery q : Request G)), fit W b) :: l)
      have logged : logger (fun _ => K) q l = (ν (readQuery q)).map fun b =>
          (fit W b, (word W (bitsOf (readQuery q : Request G)), fit W b) :: l) := by
        rw [logger, writes q _ spells, PMF.map_comp, ← spells.2]
        rfl
      rw [along_put, ite_eq_left passes, Process.party, Process.call_ask, Process.run_ask, logged, writes q _ spells]
      simp only [PMF.bind_map, PMF.map_bind]
      exact ⟨asked.bind fun b hb => (rest b hb).1, fun F => (asked.bind fun b hb => (rest b hb).2) F⟩
    · exact ⟨fun F => (wp_tick _).trans ((zero_add _).trans ((ih () trivial h l).1 F)),
        fun F => (wp_loop_eq (Laws.good ..) ..).trans ((zero_add _).trans ((ih () trivial h l).2 F))⟩

variable (W ν) in
/-- A word is seen as the request that it spells, with a possible outcome. -/
private def spelt : Display (coinSig ⊞ wordSig W) ((Bool ⊕ Σ _ : Request G, List Bool) ⊕ BinaryTree) :=
  (openly fun T l => l ∈ (ν T).support).withCalls (S' := coinSig ⊞ wordSig W) fun
    | .inl n => (openly fun T l => l ∈ (ν T).support).call (.inl n)
    | .inr q => fun l r => IsQuery q (readQuery q : Request G) ∧
      ∃ b ∈ (ν (readQuery q)).support, l = [.inl (.inr ⟨readQuery q, b⟩)] ∧ r = some (fit W b)

include fair in
/-- An execution with possible outcomes is one of the party. -/
private theorem Keeps.seenBy (h : Keeps K ok f t.party s) (writes : Writes ν K) {es y}
    (run : (along ok f out t s).Shown (openly fun T l => l ∈ (ν T).support) es (some y)) :
    ∃ a, y = out a ∧ SeenBy (spelt W ν) t es a := by
  induction fair generalizing s es with
  | ret => exact ⟨_, (shown_pure.1 run).2, shown_pure.2 ⟨(shown_pure.1 run).1, rfl⟩⟩
  | coin _ ih =>
    rw [along_coin] at run
    obtain ⟨_, ω, _, toss, rest, rfl⟩ := shown_bind.1 run
    refine (ih _ (h.coin _) rest).imp fun _ => .imp_right fun later => ?_
    rw [SeenBy, Process.text_draw]
    exact Shown.bind toss later
  | @ask _ q k _ ih =>
    obtain q | v := q
    · obtain ⟨spells, passes, later⟩ := Keeps.ask (k := fun r => (k r).party) h
      rw [along_put, ite_eq_left passes] at run
      obtain ⟨_, b, _, call, rest, rfl⟩ := shown_bind.1 run
      obtain ⟨possible, rfl⟩ := openly_query call
      have answer : fit W b ∈ (K q).support := writes q _ spells ▸ (PMF.mem_support_map_iff ..).2 ⟨b, possible, rfl⟩
      exact (ih _ trivial (later _ answer) rest).imp fun _ => .imp_right
        (Shown.bind (a := fit W b) ⟨spells, b, possible, rfl, rfl⟩)
    · obtain ⟨_, _, _, first, rest, rfl⟩ := shown_bind.1 run
      obtain ⟨_, _, _, idle, noted, rfl⟩ := shown_bind.1 first
      obtain rfl := shown_tick idle
      exact (ih () trivial h rest).imp fun _ => .imp_right
        (Shown.bind (Shown.bind (Shown.last (shown_pure.2 ⟨rfl, rfl⟩)) noted))

end

/-! ## The dry run -/

variable (G o) in
/-- All qubits show zero. -/
private noncomputable def zeros (R : Request G) : PMF (List Bool) := .pure (.replicate (R.width o) false)

private theorem obeys_zeros : Obeys (fun _ : Transcript (oracleAndCoin W) => reply (zeros G o)) (anyOutcome G a o) :=
  writes_reply.obeys fun _ _ _ hy =>
    ⟨_, (PMF.mem_support_pure_iff ..).1 (PMF.pure_map .. ▸ hy), List.length_replicate⟩

variable (B) in
/-- The directions of the calls, if there are at most `B`. -/
private def few (R : Request G) : List Bool := if R.directions.length ≤ B then R.directions else []

variable (G o B) in
/-- The answer is zero, and the directions of the calls are noted. -/
private noncomputable def note (q : BitVec W) (s : List Bool) : Process silent (BitVec W × List Bool) :=
  .ret (fit W (.replicate ((readQuery q : Request G).width o) false), s ++ few (G := G) B (readQuery q))

variable (G o B) in
/-- The directions of the calls in a run in which all qubits show zero. -/
private noncomputable def dryRun (t : Process (wordSig W) α) : PMF (List Bool) :=
  ((t.simulate (S := wordSig W) (note G o B) []).call fun q : Empty => q.elim).map Prod.snd

private theorem dryRun_eq {t : Process (wordSig W) α} : dryRun G o B t =
    (t.run (queryLog (S := wordSig W) (reply (zeros G o))) []).map
      fun z => z.2.reverse.flatMap (few (G := G) B <| readQuery ·) := by
  have := Process.run_map_state (S := wordSig W) (h := queryLog (S := wordSig W) (reply (zeros G o)))
    (g := fun q s => (note G o B q s).call fun q : Empty => q.elim)
    (fun l : List (BitVec W) => l.reverse.flatMap (few (G := G) B <| readQuery ·))
    (fun q s => by simp [queryLog, reply, zeros, note, PMF.pure_map]) t []
  rw [dryRun, Process.call_sim, show ([] : List Bool) = ([] : List (BitVec W)).reverse.flatMap _ from rfl, ← this,
    PMF.map_comp]
  rfl

section
variable [Gates.Matrices G] [Gates.Lawful G] [Spelling G] [HMode] [Phase] [Hosts G] {V : QuantumCircuit G}
  (hV : V.WellFormed)
include hV

omit [Enc G] [Enc.Injective G] in
/-- The answers have the right length. -/
private theorem spec_subset {E : HEnv} [Spelling.Sound G E] (T : Request G) :
    serving V ⊤ V.law T ⊆ anyOutcome G V.inputQubits V.outputQubits T := by
  intro μ hμ wf y hy
  obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff ..).1 (Request.eq_of_mem (E := E) hV wf hμ ▸ hy)
  exact ⟨l, rfl, Request.length_of_law hl⟩

omit [Enc.Injective G] in
/-- Calls that are the same whatever the outcomes are, are the same with `V`. -/
theorem FixedCalls.asks (E : HEnv) [Spelling.Sound G E] [Enc α] {P : PolyOracleProgram} {u : ℕ} {x : α} {p}
    (h : FixedCalls G P u x V.inputQubits V.outputQubits B p) :
    P.Asks u x (serving V ⊤ V.law) (·.reverse.flatMap (·.directions.map (true && ·)) <+: p) :=
  PolyOracleProgram.Asks.mono h.2 (spec_subset (E := E) hV) fun _ e => by simp [e]

end

/-! ## The interpreted program has the law of the program -/

open Classical in
/-- If the program halts in time with the oracle `K`, the interpreter plays its runs and no others. The challenger `H`
answers as `K` does and keeps `φ` of the exchanges. -/
private theorem prob_eq_run {P : Prog Machine.Names Empty} {ps input n m} {σ : Type} {φ : Log W → σ}
    {H : BitVec W → σ → PMF (BitVec W × σ)} (answers : ∀ l q, H q (φ l) = (K q).map fun a => (a, φ ((q, a) :: l)))
    (halts : (AnswerLaw.law fun _ => K).prob (m := m) P ps n input ⊤ = 1) (R : σ → BitVec m → Prop) :
    ((AnswerLaw.law fun _ => K).prob (m := m) P ps n input fun r => R (φ r.side.base.log) r.out) =
      ((oracleProc P ps input W n m).run (S := wordSig W) H (φ [])).toOuterMeasure {z | R z.2 (z.1.getD 0)} := by
  let μ := (oracleProc P ps input W n m).run (S := wordSig W) H (φ [])
  have played (R : σ → BitVec m → Prop) : ((AnswerLaw.law fun _ => K).prob (m := m) P ps n input
      fun r => R (φ r.side.base.log) r.out) ≤ μ.toOuterMeasure {z | R z.2 (z.1.getD 0)} := by
    refine (kernel_mean_le (fun _ _ => (Process.run_query (S := wordSig W) ..).trans (answers ..))
      fun w l => if R l w then 1 else 0).trans ?_
    rw [PMF.toOuterMeasure_apply]
    exact ENNReal.tsum_le_tsum (by rintro ⟨_ | _, _⟩ <;> simp [Set.indicator_apply, μ, oracleProc])
  have split : 1 ≤ ((AnswerLaw.law fun _ => K).prob (m := m) P ps n input fun r => R (φ r.side.base.log) r.out) +
      (AnswerLaw.law fun _ => K).prob (m := m) P ps n input fun r => ¬R (φ r.side.base.log) r.out :=
    halts.ge.trans ((OracleLaw.mean_mono fun r => by by_cases R (φ r.side.base.log) r.out <;> simp [*]).trans
      OracleLaw.mean_add_le)
  have total : μ.toOuterMeasure {z | R z.2 (z.1.getD 0)} + μ.toOuterMeasure {z | ¬R z.2 (z.1.getD 0)} = 1 := by
    rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← μ.tsum_coe]
    exact tsum_congr fun z => congrFun (Set.indicator_self_add_compl _ μ) z
  refine (played R).antisymm (ENNReal.le_of_add_le_add_right
    (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans total.le)) ?_)
  exact total.le.trans (split.trans (add_le_add_right (played fun l r => ¬R l r) _))

section
variable {γ : Type} [Enc γ] [Enc α] {P : PolyOracleProgram} {κ u : ℕ} {x : α} {input} {Φ : PMF (Option γ) → Prop}

/-- The program as a party with an oracle for words. -/
private noncomputable abbrev party (P : PolyOracleProgram) (κ u : ℕ) (input : List Crypto.Word) :=
  oracleProc P.prog [κ, u] input (P.width κ u) (P.time κ u) (P.width κ u)

/-- The same with the records of the states. -/
private noncomputable abbrev diary (P : PolyOracleProgram) (κ u : ℕ) (input : List Crypto.Word) :=
  statewise (Process.put (S := wordSig (P.width κ u))) P.prog [κ, u] input (P.time κ u) (P.width κ u)

private theorem party_diary : (diary P κ u input).party = party P κ u input := party_statewise ..

private theorem passage_diary {K} (writes : Writes ν K) (halts : P.prob u input (κ := κ) (fun _ => K) ⊤ = 1) {es r}
    (run : SeenBy (spelt _ ν) (diary P κ u input) es r) :
    ∃ c, Passage (seenAs fun _ l => writeAns (P.width κ u) (some l))
      (.start P.prog [κ, u] input []) es c ∧
      r = some (readBits c.C.mem (c.C.aregs 0) _) := by
  have answered {q l w} (asked : SeenBy (spelt _ ν) (Process.put (S := wordSig (P.width κ u)) q) l w) :
      w ∈ (K q).support ∧ ∃ l', l = l'.map .inl ∧
        seenAs (fun _ l => writeAns (P.width κ u) (some l)) ⟨some none, q, w⟩ l' := by
    obtain ⟨l, _, _, ⟨spells, b, possible, rfl, ⟨⟩⟩, last, rfl⟩ := shown_bind.1 asked
    obtain ⟨rfl, rfl⟩ := shown_pure.1 last
    exact ⟨writes q _ spells ▸ (PMF.mem_support_map_iff ..).2 ⟨b, possible, rfl⟩,
      [.inr ⟨_, b⟩], rfl, _, b, rfl, fun _ other => other.unique spells, rfl⟩
  have sees := Faithful.of_tosses (D := spelt _ ν) (fun _ _ => openly_note (ans := ⊤))
    (fun _ _ => openly_coin (ans := ⊤)) (fun _ => rfl) fun _ _ _ asked => (answered asked).2
  refine sees.passage_of_sure halts ?_ run
  rintro _ (_ | _ | ⟨⟨⟩⟩) q l w asked
  exacts [PMF.mem_support_uniformOfFintype _, (answered asked).1]

private theorem gives_word (h : (bitsOf x).length ≤ 64 * κ) : Gives κ (toWords (word (64 * κ) (bitsOf x))) x :=
  ⟨by simp [toWords, words, wordBits]; omega, by rw [wordsNum_toWords]; exact prefix_bitList_word h⟩

variable {L : OracleClass (Request G) fun _ => List Bool} {K : BitVec (P.width κ u) → PMF (BitVec (P.width κ u))}
  (obeys : Obeys (fun _ => K) L) (hx : Gives κ input x)
include obeys hx

omit [Enc.Injective G] in
/-- The program halts in time in the runs that occur. -/
private theorem halts_of_asks {R} (h : P.Asks u x L R) : P.prob u input (κ := κ) (fun _ => K) ⊤ = 1 :=
  Tape.prob_eq_one_of_imp (h κ input hx _ obeys) fun _ _ => trivial

/-- The queries that occur. -/
private theorem read_queries {R} (h : P.Asks u x L R) {z}
    (hz : z ∈ ((party P κ u input).run (queryLog (S := wordSig _) K) []).support) :
    (∀ q ∈ z.2, IsQuery q (readQuery q : Request G)) ∧ R (z.2.map readQuery) := by
  have played := prob_eq_run (φ := .map Prod.fst) (H := queryLog (S := wordSig _) K) (fun _ _ => rfl)
    (halts_of_asks obeys hx h) fun l _ => (∀ q ∈ l, IsQuery q (readQuery q : Request G)) ∧ R (l.map readQuery)
  refine (PMF.toOuterMeasure_apply_eq_one_iff ..).1 (played.symm.trans ?_) hz
  refine Tape.prob_eq_one_of_imp (h κ input hx _ obeys) fun r asked => ⟨?_, by simpa using! asked.read⟩
  obtain ⟨l, queries, -⟩ := asked
  refine List.forall_mem_map.2 (List.forall_mem_iff_getElem.2 fun i hi => ?_)
  have hq := queries.get hi (queries.length_eq ▸ hi)
  exact hq.read.symm ▸ hq

/-- The queries that occur are read as they are, and the list is kept. -/
private theorem keeps (formed : P.Asks u x L (∀ S ∈ ·, S.WF a o)) (size : P.Spends u x L Request.size B)
    {f : Request G → List Bool} {s} (listed : P.Asks u x L (·.reverse.flatMap f <+: s)) :
    Keeps K (fun R => R.WF a o ∧ R.size ≤ B) f (party P κ u input) s := by
  intro l q next
  obtain ⟨z, hz, later, all⟩ := exists_mem_run (s := []) next
  have mem : q ∈ z.2 := by simp [← all]
  have read : (readQuery q : Request G) ∈ z.2.map readQuery := List.mem_map_of_mem mem
  obtain ⟨spelt, wf⟩ := read_queries obeys hx formed hz
  refine ⟨⟨spelt q mem, wf _ read, (List.le_sum_of_mem (List.mem_map_of_mem read)).trans
    (read_queries obeys hx size hz).2⟩, .trans ?_ (read_queries obeys hx listed hz).2⟩
  simp [← all, List.flatMap_map]

omit obeys in
/-- The dry run finds the directions if they do not depend on the run. -/
private theorem eq_of_mem_dryRun {p q} (h : FixedCalls G P u x a o B p)
    (hq : q ∈ (dryRun G o B (party P κ u input)).support) : q = p := by
  rw [dryRun_eq, PMF.mem_support_map_iff] at hq
  obtain ⟨z, hz, rfl⟩ := hq
  obtain rfl := (read_queries obeys_zeros hx h.2 hz).2
  rw [← List.map_reverse, List.flatMap_map] at h ⊢
  exact List.flatMap_congr fun q mem =>
    ite_eq_left ((List.sublist_flatten_of_mem (List.mem_map_of_mem mem)).length_le.trans h.1)

end

variable (G) in
/-- The program `P`, told `u` and given `x`, is interpreted. It makes the requests that are well formed and have size at
most `B`, as long as the directions of the calls, or their number if `keep` fails, follow the list `s`. -/
noncomputable def interpreted (P : PolyOracleProgram) (κ u a o B : ℕ) (keep : Bool) (s : List Bool)
    (x : Fin (64 * κ) → Bool) :
    Alg (runSig G) (Fin (P.width κ u) → Bool) :=
  along (fun R => R.WF a o ∧ R.size ≤ B) (·.directions.map (keep && ·)) (fun r k => (r.getD 0).getLsbD k)
    (diary P κ u (toWords (.ofFnLE x))) s

omit [Enc.Injective G] in
/-- If only the number of calls is bounded, the list is constant. -/
theorem asks_replicate {P : PolyOracleProgram} {u : ℕ} [Enc α] {x : α} {L : OracleClass (Request G) fun _ => List Bool}
    {p : Request G → ℕ} (le : ∀ T, T.directions.length ≤ p T) {Q} (h : P.Spends u x L p Q) :
    P.Asks u x L (·.reverse.flatMap (·.directions.map (false && ·)) <+: .replicate Q false) := by
  refine PolyOracleProgram.Asks.mono h (fun _ => subset_rfl) fun l hl => ?_
  have count : (l.map (·.directions.length)).sum ≤ Q := (List.sum_le_sum fun T _ => le T).trans hl
  refine List.prefix_replicate_iff.2 ⟨?_, List.eq_replicate_iff.2 ⟨rfl, by simp⟩⟩
  simpa [List.length_flatMap, List.map_reverse] using count

end

/-! ## The hypotheses of the last sentence can be met -/

/-- The program and its input determine the directions. -/
theorem FixedCalls.unique {α : Type} [Enc α] {P : PolyOracleProgram} {u a o B : ℕ} {x : α} {p p' : List Bool}
    (h : FixedCalls G P u x a o B p) (h' : FixedCalls G P u x a o B p') : p = p' :=
  have given := gives_word (x := x) (κ := (bitsOf x).length) (by omega)
  have ⟨_, mem⟩ := (dryRun G o B (party P _ u _)).support_nonempty
  (eq_of_mem_dryRun given h mem).symm.trans (eq_of_mem_dryRun given h' mem)

section
variable [Gates.Matrices G] [Gates.Lawful G] [Spelling G] [Spelling.Sound G E] [HMode] [Phase] [Hosts G]

omit [Enc.Injective G] in
include E in
/-- Witness: the program that passes its input on as a request makes the calls of this request on all answers. -/
theorem exists_fixedCalls :
    ∃ P : PolyOracleProgram, ∀ (T : Request G) (V : QuantumCircuit G),
      V.WellFormed → T.WF V.inputQubits V.outputQubits →
    FixedCalls G P V.outputQubits T V.inputQubits V.outputQubits T.size T.directions ∧
      ∀ μ ∈ serving V ⊤ V.law T, Calling V ⊤ V.law P V.outputQubits T T.size (· = μ) := by
  let Γ := told (·.2) fun i : Request G × ℕ => i.1
  have given : Poly Γ fun i => (UnaryNumber.mk i.2, i.1) := .given
  have fast : Fast (O := fun _ _ => List Bool) Γ (fun i (T : Request G) => T.width i.2 * 2 + 1)
      fun i => Common.query i.1 := by
    refine ⟨.ask ((PolyT.const _).cons given.snd) (.of_le
      ((((polyU_request_width given.fst given.snd).bd.mul (.const 2)).add (.const 1)).add (.const 2)) ?_),
      ((polyU_request_width given.fst.weaken .var).un_mul (.un_const 2)).un_succ, PolyDec.list .bool⟩
    rintro _ (_ | l) h
    exacts [Nat.le_add_left .., (add_comm ..).le.trans (Nat.add_le_add_right (h l rfl) 2)]
  obtain ⟨s, carries⟩ := fast.exists_oalg
  refine ⟨s.oalg, fun T V hV wf => ?_⟩
  have total := total_serving (E := E) hV
  have runs {Φ} :=
    (carries (T, V.outputQubits)).runs (serving V ⊤ V.law) (·.WF V.inputQubits V.outputQubits) ⊤ Φ (.ask wf)
      (by simp)
  have asks := (carries (T, V.outputQubits)).executes.asks (xs := [T]) (runs (Φ := ⊤) fun _ _ => trivial).halts .ask
  refine ⟨⟨T.length_directions_le, (asks _).mono (fun _ => subset_rfl) (by rintro _ rfl; simp)⟩, fun μ hμ =>
    ⟨(asks _).mono (fun _ => subset_rfl) (by rintro _ rfl; simpa using wf),
      (asks _).mono (fun _ => subset_rfl) (by rintro _ rfl; simp), (runs fun ν hν => hν.eq_of_dist (.ask ?_)).output⟩⟩
  have read : μ.map (clip (T.width V.outputQubits * 2 + 1)) = μ := by
    refine PMF.map_eq_self fun o ho => clip_of_le fun y hy => ?_
    obtain ⟨l, hl, length⟩ := spec_subset (E := E) hV T hμ wf o ho
    obtain rfl := Option.mem_unique hl hy
    exact (leafCount_bits_le _).trans_eq (by rw [length, mul_comm])
  have only : serving V ⊤ V.law T = {μ} := Set.eq_singleton_iff_unique_mem.2
    ⟨hμ, fun ν hν => (Request.eq_of_mem (E := E) hV wf hν).trans (Request.eq_of_mem hV wf hμ).symm⟩
  exact (congrArg _ only).trans (Set.image_singleton.trans (congrArg _ read))

end

/-! ## Time -/

private theorem runs_put {Γ : Ctx} {W : Γ.ι → ℕ} (hW : PolyU Γ W) {ans} :
    Cryptography.Runs (Γ.ext (fun i => BitVec (W i)) fun _ _ => True) ans fun p =>
      Process.put (S := wordSig (W p.1)) p.2.1 :=
  .query (S := fun p : (Γ.ext (fun i => BitVec (W i)) fun _ _ => True).ι => wordSig (W p.1) ⊞ markSig)
    (Poly.sigEnc_inl .var) (.of_le (by poly) fun _ a _ => leafCount_bitVec a)

section
variable [Gates.Readable G] {Γ : Ctx} {a o B W : Γ.ι → ℕ} {γ δ : Γ.ι → Type} [∀ i, Enc (γ i)] [∀ i, Enc (δ i)]
  (ho : PolyU Γ o) (hW : PolyU Γ W)
include ho hW

private theorem brisk_along {s : Γ.ι → List Bool} {ok : Γ.ι → Request G → Prop} {f : Γ.ι → Request G → List Bool}
    {out : ∀ i, γ i → δ i} {t : ∀ i, Text (wordSig (W i)) (γ i)} (h : Cryptography.Runs Γ (fun _ => ⊤) t)
    (hs : Poly Γ s) (hok : Poly (Γ.all fun _ => Request G) fun p => ok p.1 p.2.1)
    (hf : Poly (Γ.ext (fun _ => Request G) ok) fun p => f p.1 p.2.1) (hout : Poly (Γ.all γ) fun p => out p.1 p.2.1) :
    Brisk Γ (fun i => AllowedAnswers.add (S := coinSig) (S' := reqSig G) ⊤ fun R l => l.length ≤ R.width (o i)) fun i =>
      along (ok i) (f i) (out i) (t i) (s i) := by
  have short {Δ : Ctx} {φ : Δ.ι → Γ.ι} {R : Δ.ι → Request G} (hφ : Δ.Le Γ φ) (hR : Poly Δ R) :
      Small Δ (fun _ => List Bool) fun j l => l.length ≤ (R j).width (o (φ j)) :=
    .of_le (((polyU_request_width (ho.le hφ) hR).bd.mul (.const 2)).add (.const 1)) fun _ l le =>
      (leafCount_bits_le l).trans (by omega)
  have kept {i q s r ans} (o : (check (W := W i) (ok i) (f i) q s).CanReturn ans r) : r.2.Sublist s := by
    unfold check at o; split at o
    · obtain ⟨_, -, rfl⟩ := o; exact List.drop_sublist ..
    · obtain rfl := o; exact .refl _
  refine ((Cryptography.Runs.sim (S := fun i => wordSig (W i) ⊞ markSig) (ok := fun _ _ => True) (fun _ _ => True) h
    (fun _ _ _ => trivial) hs (fun _ => trivial) (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩) ⟨_, .const 0, ?_⟩
    (.answer_cases ?_ ?_)).map (hout.at Ctx.Le.refl.ext Poly.var.fst fun _ => trivial)).brisk_noting
      (short Ctx.Le.refl.ofQuery .var)
  · rintro i (q | v) - s - r o
    · exact leafCount_le_of_sublist (kept o)
    · obtain ⟨_, -, rfl⟩ := o
      exact le_rfl
  · let Δ := (Γ.query (fun i => wordSig (W i)) fun _ _ => True).ext (fun _ => List Bool) fun _ _ => True
    have up : Δ.Le Γ (·.1.1) := Ctx.Le.refl.ofQuery.ext
    have read : Poly Δ fun p => (readQuery p.1.2.1 : Request G) :=
      poly_readQuery polyDec_request (hW.le up) (Poly.var (Γ := Γ) (α := fun i => BitVec (W i))).weaken
    have part {R : Δ.ι → Prop} (fits : ∀ p, R p → ok p.1.1 (readQuery p.1.2.1)) :
        Poly (Δ.sub R) fun p => f p.1.1.1 (readQuery p.1.1.2.1) := hf.at up.sub read.weakenSub fun p => fits _ p.2
    have begins := ((part fun _ => id).eq (.list_take_un (part fun _ => id).un_length Poly.var.weakenSub)).congr_iff
      fun _ => List.prefix_iff_eq_take.symm
    classical
    exact .ite ((hok.at up read fun _ => trivial).and begins)
      (.bind (.query (S := fun _ => reqSig G ⊞ markSig) (Poly.sigEnc_inl (S := fun _ => reqSig G) read.weakenSub)
        (short up.sub read.weakenSub)) (fun _ _ _ => trivial)
        (.ret ((poly_writeAns (hW.le up.sub.ext) Poly.var.some).mk
          (.list_drop_un (part fun _ => And.left).weaken.un_length Poly.var.weakenSub.weaken))) fun _ _ _ => rfl)
      (.ret (Poly.bv_zero.mk Poly.var.weakenSub))
  · exact (Cryptography.Runs.query (S := fun _ => reqSig G ⊞ markSig) (Poly.sigEnc_inr Poly.query.weaken)
      .unit).map
      (Poly.var.mk Poly.var.weaken)

/-- The outcome of one dry run, the one whose coins are zero, is computed in polynomial time. -/
private theorem exists_dryRun [Γ.Metered] {t : ∀ i, Process (wordSig (W i)) (γ i)}
    (h : EffI Γ (fun _ => true) (fun _ => ⊤) t) (hB : PolyU Γ B) :
    ∃ p, Poly Γ p ∧ ∀ i, p i ∈ (dryRun G (o i) (B i) (t i)).support := by
  let Δ := Γ.query (fun i => wordSig (W i)) fun _ _ => True
  have read : Poly Δ fun x => (readQuery x.2.1 : Request G) :=
    poly_readQuery polyDec_request hW.weaken (Poly.var (Γ := Γ) (α := fun i => BitVec (W i)))
  have zero := poly_writeAns hW.weaken (.some (.list_replicate (polyU_request_width ho.weaken read) (.const false)))
  have dirs : Poly Δ fun x => few (G := G) (B x.1) (readQuery x.2.1) :=
    .ite ((poly_request_calls read).nat_le hB.toPoly.weaken)
      (poly_request_directions (hB.bd.weaken.weakenSub.of_le (·.2)) read.weakenSub) .nil
  have notes : Cryptography.Handling Γ (fun _ => true) (fun _ => ⊤) (fun _ _ => True) fun i => note G (o i) (B i) :=
    ⟨.ret (zero.weaken.mk (Poly.var.list_append dirs.weaken)), _, dirs.leafCount, fun _ _ _ _ out =>
      ⟨trivial, out ▸ (Nat.le_succ _).trans_eq (leafCount_append ..)⟩⟩
  have noted := notes.sim h (fun _ _ _ => trivial) (fun _ _ _ _ _ => trivial) .nil fun _ => trivial
  have run : Eff Γ (fun _ => true) fun i => dryRun G (o i) (B i) (t i) := (Eff.of_silent noted).map Poly.var.snd
  obtain ⟨ρ, f, hρ, hf, law⟩ := run.exists_tape
  refine ⟨fun i => f i (.replicate (ρ i) false), ?_, fun i => ?_⟩
  · exact hf.feed (f := f) .refl (.list_replicate hρ (.const false)) fun _ => List.length_replicate.ge
  · rw [law i _ le_rfl]
    exact (PMF.mem_support_map_iff ..).2 ⟨_, Cryptography.mem_support_coins.2 List.length_replicate, rfl⟩

end

/-- The program is interpreted. -/
private theorem runs_diary (P : PolyOracleProgram) {Γ : Ctx} {κ u : Γ.ι → ℕ} (hκ : PolyU Γ κ) (hu : PolyU Γ u) :
    Cryptography.Runs (Γ.all fun i => (Fin (64 * κ i) → Bool)) (fun _ => ⊤) fun p =>
      diary P (κ p.1) (u p.1) (toWords (BitVec.ofFnLE p.2.1)) := by
  have hn : PolyU Γ fun i => 64 * κ i := (Poly.un_const 64).un_mul hκ
  have hW := P.poly_width hκ hu
  have hN : PolyU Γ fun i => P.time (κ i) (u i) := ((hn.un_add hu).un_add (.un_const 2)).un_pow _
  have x : Poly (Γ.all fun i => (Fin (64 * κ i) → Bool)) fun p => toWords (BitVec.ofFnLE p.2.1) :=
    .toWords hn.weaken (.bv_ofFnLE hn.weaken (by poly))
  exact (runs_statewise P.prog (ans := fun _ => ⊤) (hκ.toPoly.cons (hu.toPoly.cons .nil)).weaken
    ((hκ.bd.add hu.bd).weaken.of_le fun _ => by simp) x hW.weaken hW.weaken hN.weaken
    (runs_put hW.weaken)).anti fun _ => fun | .inl _, _, _ | .inr _, _, _ => trivial

/-! ## The interpreted program -/

section
variable {P : PolyOracleProgram} {κ u a o B : ℕ} {keep : Bool} {s : List Bool} {job : Request G → HJob}

private theorem fair_diary (x : Fin (64 * κ) → Bool) : ∃ n, (diary P κ u (toWords (.ofFnLE x))).Fair ⊤ n :=
  have ⟨_, _, fair⟩ := (runs_diary P (Γ := .of Unit) (.un_const κ) (.un_const u)).exists_fair
  ⟨_, fair ⟨(), x, trivial⟩⟩

private theorem costs_interpreted {x ans} : Costs (S := runSig G) ans (Sum.elim ⊤ fun R => R.WF a o ∧ R.size ≤ B)
    (Sum.elim 0 fun R => (R.directions.map (keep && ·)).length) 0 (interpreted G P κ u a o B keep s x) s.length ⊤ :=
  costs_along (fair_diary x).choose_spec

private theorem flags_interpreted (flags : ∀ R, (job R).gates.flags = R.directions) {x H y}
    (T : ((interpreted G P κ u a o B keep s x).subst (runner job o).run).Shown (.aloud holeAns) H y) :
    ((Hole.flagsOf H).map (keep && ·)).Sublist s :=
  flags_along (fair_diary x).choose_spec (fun R => congrArg _ (flags R)) T

/-- The jobs for well-formed requests carry out the circuits `trial R`. -/
theorem serves_interpreted [Gates.Matrices G] [HMode] [Phase] {𝓑 : Plug} {trial : Request G → Trial (List Bool)}
    (tries : ∀ R, R.WF a o → (job R).WF a o ∧ (job R).Tries 𝓑 a o (R.out o) (trial R)) (x) :
    (runner job o).Serves a o 𝓑 (Sum.rec Trial.coins trial) (interpreted G P κ u a o B keep s x)
      ((interpreted G P κ u a o B keep s x).subst (runner job o).run) := by
  refine .subst (ans := ⊤) (fun _ _ _ => trivial) (costs_interpreted.asks.mono ?_)
  rintro (n | R) fits
  exacts [.ask ⟨HJob.wf_ofJob (wf_coinJob n), .ofJob (runs_coinJob n) (wf_coinJob n)⟩, .ask (tries R fits.1)]

variable {α : Type} [Enc α] {x : α} (hx : (bitsOf x).length ≤ 64 * κ) {L : OracleClass (Request G) fun _ => List Bool}
  (formed : P.Asks u x L (∀ S ∈ ·, S.WF a o)) (size : P.Spends u x L Request.size B)
  (listed : P.Asks u x L (·.reverse.flatMap (·.directions.map (keep && ·)) <+: s))
include hx formed size listed

/-- The interpreted program behaves as the program, if this keeps to the list. -/
theorem generates_interpreted :
    Generates L P κ u x (interpreted G P κ u a o B keep s fun k => (bitsOf x).getD k false) := by
  intro ν K laws (writes : Writes ν K)
  obtain ⟨_, fair⟩ := fair_diary (P := P) (u := u) fun k : Fin (64 * κ) => (bitsOf x).getD k false
  have list := party_diary ▸ keeps (writes.obeys laws) (gives_word hx) formed size listed
  have halts := halts_of_asks (writes.obeys laws) (gives_word hx) formed
  have word (w : BitVec (P.width κ u)) : BitVec.ofFnLE (fun k => w.getLsbD k) = w := by
    ext k hk
    simp [BitVec.getElem_ofFnLE]
  refine ⟨fun es y run => ?_, fun R => ?_⟩
  · obtain ⟨_, rfl, played⟩ := list.seenBy fair writes run
    obtain ⟨c, passage, rfl⟩ := passage_diary writes halts played
    exact ⟨c, passage, (word _).symm⟩
  rw [interpreted, (list.dist fair writes).2.chance, party_diary, PMF.pr_map, PolyOracleProgram.prob,
    prob_eq_run (φ := fun l => l) (H := logger fun _ => K) (fun _ _ => rfl) halts]
  exact congrArg (PMF.prob _) (Set.ext fun z => ⟨fun ⟨_, rfl, e⟩ => (congrArg (R z.2) (word _)).mp e,
    fun e => ⟨_, rfl, (congrArg (R z.2) (word _)).mpr e⟩⟩)

/-- With jobs whose laws agree with the oracle of the program, it has the law of the program. -/
theorem law_interpreted [Phase] {β : HBox a o} (mem : ∀ R, (((job R).law β).map (R.out o)).map some ∈ L R) {γ : Type}
    [Enc γ] {Φ : PMF (Option γ) → Prop} (output : P.Outputs u x (Obeys · L) Φ) :
    ∃ ν μ, ((interpreted G P κ u a o B keep s fun k => (bitsOf x).getD k false).subst (runner job o).run).Dist
      (holeLaws β) ν ∧ Φ μ ∧ ∀ y, spells ν y = μ (some y) := by
  obtain ⟨_, fair⟩ := fair_diary (P := P) (u := u) fun k : Fin (64 * κ) => (bitsOf x).getD k false
  have obeys := (writes_reply (W := P.width κ u)).obeys mem
  have list := party_diary ▸ keeps obeys (gives_word hx) formed size listed
  obtain ⟨μ, hμ, law⟩ := output κ _ (gives_word hx) _ obeys
  refine ⟨_, μ, (list.dist fair writes_reply).1.subst ?_, hμ, fun y => ?_⟩
  · rintro (n | R) -
    · exact ((Law.ask rfl).map _).congr ((congrArg _ (HJob.law_ofJob (wf_coinJob n) β)).trans (law_coinJob n))
    · exact (Law.ask rfl).map _
  · rw [party_diary, Process.call_eq_run, ← law y, spells, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
    exact (prob_eq_run (φ := fun _ => ()) (fun _ _ => rfl) (halts_of_asks obeys (gives_word hx) formed)
      fun _ r => Says r y).symm

end

variable (P : PolyOracleProgram) {Γ : Ctx} {κ u a o B : Γ.ι → ℕ} (hκ : PolyU Γ κ) (hu : PolyU Γ u) (ha : PolyU Γ a)
  (ho : PolyU Γ o) (hB : PolyU Γ B) [Gates.Readable G]
include hκ hu ho hB

/-- The directions of the calls in a dry run on the input `x₀`. -/
theorem exists_directions [Γ.Metered] (x₀ : BinaryTree) : ∃ p, Poly Γ p ∧ ∀ i a q, (bitsOf x₀).length ≤ 64 * κ i →
    FixedCalls G P (u i) x₀ a (o i) (B i) q → p i = q := by
  have hn : PolyU Γ fun i => 64 * κ i := (Poly.un_const 64).un_mul hκ
  have hW := P.poly_width hκ hu
  have input := Poly.toWords hn (poly_word hn (.const (bitsOf x₀)))
  have program := effI_oracleProc (ex := fun _ => true) (ans := fun _ => ⊤) P.prog
    (hκ.toPoly.cons (hu.toPoly.cons .nil)) ((hκ.bd.add hu.bd).of_le fun _ => by simp) input hW hW
    (((hn.un_add hu).un_add (.un_const 2)).un_pow P.timeExponent)
  obtain ⟨p, hp, mem⟩ := exists_dryRun (G := G) ho hW program hB
  exact ⟨p, hp, fun i _ q short h => eq_of_mem_dryRun (gives_word short) h (mem i)⟩

variable [mode : HMode] [Phase] (keep : Bool) {s : Γ.ι → List Bool} (hs : Poly Γ s)
include ha hs

/-- With jobs for its requests, the interpreted program is an algorithm with coherent calls. -/
theorem hfast_interpreted {job : ℕ → ℕ → Request G → HJob} (jobs : Request.Jobs job) :
    HFast (Γ.all fun i => (Fin (64 * κ i) → Bool)) (fun p => a p.1) (fun p => o p.1) (fun _ => 1)
      (fun p => (s p.1).length) fun p =>
        (interpreted G P (κ p.1) (u p.1) (a p.1) (o p.1) (B p.1) keep (s p.1) p.2.1).subst
          (runner (job (a p.1) (o p.1)) (o p.1)).run := by
  have hW := P.poly_width hκ hu
  let Δ := Γ.all fun i => Fin (64 * κ i) → Bool
  have brisk : Brisk Δ _ fun p => interpreted G P (κ p.1) (u p.1) (a p.1) (o p.1) (B p.1) keep (s p.1) p.2.1 :=
    brisk_along ho.weaken hW.weaken (runs_diary P hκ hu) hs.weaken (by poly [poly_request_wf, poly_request_size])
      ((poly_request_directions (hB.bd.weaken.weaken.of_le fun p => (Request.length_directions_le _).trans p.2.2.2)
        .var).list_map ((Poly.const keep).bool_and .var)) (.of_ofFn' hW.weaken⁺ (.list_ofFn hW.weaken⁺ (by poly)))
  let Θ := Δ.ext (fun _ => Request G) fun p R => R.WF (a p.1) (o p.1) ∧ R.size ≤ B p.1
  have run : HFast Θ (fun x => a x.1.1) (fun x => o x.1.1) (fun _ => 1)
      (fun x => (x.2.1.directions.map (keep && ·)).length)
      fun x => (runner (job (a x.1.1) (o x.1.1)) (o x.1.1)).run (.inr x.2.1) :=
    .run (jobs.poly (hB.bd.weaken.weaken.of_le (·.2.2.2)) ha.weaken⁺ ho.weaken⁺ .var)
      (poly_request_out ho.weaken⁺ Poly.var.weaken .var) (fun x => jobs.wf x.2.2.1)
      (hB.bd.mul (((PBd.const 4).mul (ha.bd.add ho.bd)).add (.const 2))).weaken.weaken
      (fun x => ((jobs.cost x.2.2.1).trans (Nat.mul_le_mul_right _ x.2.2.2)).trans_eq (one_mul _).symm)
      fun x => (congrArg _ (jobs.flags ..)).trans_le (List.length_map _).ge
  refine .subst brisk (.query_add (Γ := Δ) (S := fun _ => coinSig) (S' := fun _ => reqSig G) (N := fun _ => 1)
    (a := fun p => a p.1) (o := fun p => o p.1)
    (p := fun _ => Sum.elim 0 fun R => (R.directions.map (keep && ·)).length)
    (h := fun p => (runner (job (a p.1) (o p.1)) (o p.1)).run)
    (.toss (@Poly.var _ (fun _ => ℕ) (fun _ => ⟨fun n => enc (UnaryNumber.mk n)⟩) _))
    (run.le (Ctx.Le.refl.ext.cut .var fun x => costs_interpreted.asks (.inr _) x.2.2))) ?_
    (fun _ => fun | .inl _ | .inr _ => trivial) fun _ => costs_interpreted.total
  rintro _ (n | R) - _ ⟨l, length, rfl⟩
  exacts [trivial, jobs.short _ _ R l length]

omit hκ hu ha ho hB hs [Gates.Readable G] mode [Phase] [Enc.Injective G] in
/-- The program calls `V`, and the directions of the calls, or their number if `keep` fails, follow the list `s`. -/
structure CallsAlong [Gates.Matrices G] {α γ : Type} [Enc α] [Enc γ] (V : QuantumCircuit G)
    (P : PolyOracleProgram) (u : ℕ)
    (x : α) (B : ℕ)
    (keep : Bool) (s : List Bool) (Φ : PMF (Option γ) → Prop) : Prop extends Calling V ⊤ V.law P u x B Φ where
  listed : P.Asks u x (serving V ⊤ V.law) (·.reverse.flatMap (·.directions.map (keep && ·)) <+: s)

omit hκ hu ha ho hB hs [Gates.Readable G] mode [Phase] [Enc.Injective G] in
/-- Templates of size at most `B` in all contain at most `B` calls. -/
theorem CallsAlong.of_coherent [Gates.Matrices G] {α γ : Type} [Enc α] [Enc γ] {V : QuantumCircuit G}
    {P : PolyOracleProgram} {u B : ℕ} {x : α} {Q} {Φ : PMF (Option γ) → Prop} (h : P.Coherent u x V Q B Φ G) :
    CallsAlong V P u x B false (.replicate B false) Φ :=
  ⟨h.calling, asks_replicate Request.length_directions_le h.calling.size⟩

variable [Gates.Matrices G] [Gates.Lawful G] [Spelling G]

omit hκ hu ha ho hB hs [Gates.Readable G] [Enc.Injective G] [Gates.Lawful G] in
variable (G) in
/-- With copies of a circuit `V` the unit imitates `P` and has its law, on the inputs on which `P` keeps to the list. If
`keep` holds, there is one copy for each member of the list, otherwise there are two. -/
structure Interprets {κ u : ℕ} (U : HUnit (64 * κ) (P.width κ u)) (a o B : ℕ) (keep : Bool) (s : List Bool) : Prop where
  wf : U.WF a o
  calls : U.calls = Hole.applications keep s
  imitates {V : QuantumCircuit G} (hV : V.WellFormed) (ins : V.inputQubits = a) (outs : V.outputQubits = o)
    {ok : ∀ {α : Type} [Enc α], α → Prop} :
    (∀ (α : Type) [Enc α] (x : α), ok x → ∃ (γ : Type) (_ : Enc γ), ∃ Φ, CallsAlong (γ := γ) V P u x B keep s Φ) →
      Imitates V (U.template G) P κ u ok
  law {V : QuantumCircuit G} (hV : V.WellFormed) (ins : V.inputQubits = a) (outs : V.outputQubits = o) {α γ : Type}
    [Enc α] [Enc γ] {x : α}
    {Φ : PMF (Option γ) → Prop} : (bitsOf x).length ≤ 64 * κ → CallsAlong V P u x B keep s Φ → ∃ μ, Φ μ ∧ ∀ y,
      spells ((U.circuit V.trim).law fun k => (bitsOf x).getD k false) y = μ (some y)

/-- The units of Fact 2.2 and of its variant in the proof of Lemma 18.8. -/
theorem exists_interprets (E : HEnv) [Spelling.Sound G E] [Hosts G] [Spelling.Polys G] [Gates.Bounded G] [HSlot.Listed]
    (hΓ : (QCtx.of Γ).Ok) (allow : mode.allow) : ∃ U : ∀ i, HUnit (64 * κ i) (P.width (κ i) (u i)),
      Composes Γ a o (fun i => Hole.applications keep (s i)) U G ∧
        ∀ i, Interprets G P (U i) (a i) (o i) (B i) keep (s i) := by
  have jobs := Request.jobs (G := G) allow
  have fast := hfast_interpreted P hκ hu ha ho hB keep hs jobs
  obtain ⟨U, hU, wf, impl⟩ := composition_fixed (G := G) (E := E) (allow := allow) fast hΓ ha ho
    ((Poly.un_const 64).un_mul hκ) (P.poly_width hκ hu) hs fun _ _ _ => flags_interpreted (jobs.flags _ _)
  refine ⟨U, hU, fun i => ⟨(wf i).1, (wf i).2.1, ?_, ?_⟩⟩
  · rintro ⟨_, _, w, l⟩ hV (rfl : _ = a i) (rfl : _ = o i) ok calls
    refine ⟨interpreted G P (κ i) (u i) (a i) (o i) (B i) keep (s i),
      (congrArg Universal.OnFixed HJob.steps_written).mpr (wf i).2.2.steps, (impl i w l hV).2
      (fun x => generating _ _) fun x _ => spells_generating hV
      (serves_interpreted (fun R wf => ⟨jobs.wf wf, Request.tries hV wf allow⟩) x), fun α _ x hx mem => ?_⟩
    obtain ⟨γ, _, Φ, h⟩ := calls α x mem
    exact generates_interpreted hx h.formed h.size h.listed
  · rintro ⟨_, _, w, l⟩ hV (rfl : _ = a i) (rfl : _ = o i) α γ _ _ x Φ hx h
    choose ν dist using fun x => fast.exists_dist ⟨i, x, trivial⟩ (QuantumCircuit.box _ hV (QuantumCircuit.blank _) E)
    obtain ⟨_, μ, text, hμ, spelt⟩ :=
      law_interpreted hx h.formed h.size h.listed (Request.law_mem (E := E) hV) h.output
    have same := (((impl i w l hV).1 ν fun x _ => dist x).law _ trivial).trans ((dist _).unique text)
    exact ⟨μ, hμ, fun y => (congrArg (spells · y) same).trans (spelt y)⟩

end QL.P03
