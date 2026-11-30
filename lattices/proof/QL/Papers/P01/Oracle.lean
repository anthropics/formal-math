/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.PartTwo
import QL.P01.Zero.Around
import QL.P01.Claims.Programs.ByProgram
import QL.P01.Claims.Programs.WithOracle
import QL.Text.Alg.Records.Queries
import QL.P01.Decode.Lattice.VJ
public import QL.P01.Zero.Trusted.Filtration
import QL.Papers.P01.Hermite
import QL.Papers.P01.ModuleLWE
import QL.Close.Words.Answered
import QL.Papers.P01.Runs
import QL.P01.Zero.Trusted.Finder
import QL.Papers.Texts
public import QL.Close.Letters.Exist

/-! # Paper 1: algorithms with a filtration oracle and Theorem B (a), in their short form -/

namespace QL.P01

open Alg Common Common.Letter Crypto ModuleLattices Real

/-- Rows in Hermite normal form are the basis by which the library writes the sublattice. -/
private theorem basisRows_listSpan {r : ℕ} {rows : List (Fin r → ℤ)} (h : IsHNF (.of rows.get)) :
    basisRows (listSpan ℤ rows) = rows := by
  have span : rowSpan (.of rows.get) = listSpan ℤ rows := congrArg _ (Set.ext fun _ => List.mem_iff_get.symm)
  have rank : Module.finrank ℤ (listSpan ℤ rows) = rows.length := span ▸ h.finrank_rowSpan
  rw [basisRows, hnfOf, ← List.ofFn_get rows]
  congr 1
  · rwa [List.ofFn_get]
  · rw [List.ofFn_get, rank, ← span, h.hnfBasis_rowSpan]
    rfl

/-- A filtration oracle answers as the oracle of the library does. -/
private theorem IsFiltrationOracle.answer {answer} (h : IsFiltrationOracle answer) (X : ModuleLattice) :
    answer (bitsOf X.query) = bitsOf ((filtrationOf X.G).map basisRows) := by
  obtain ⟨Y, spelt, form, canonical⟩ := h X
  rw [X.bitsOf_query, spelt, ← X.hasFiltration_iff.1 canonical, List.map_map]
  exact congrArg _
    ((List.map_id _).symm.trans (List.map_congr_left fun W mem => (basisRows_listSpan (form W mem)).symm))

/-- The oracle of the library, on strings. -/
private noncomputable def answering (s : List Bool) : List Bool :=
  (read s : Option FiltQuery).elim [] fun y => bitsOf ((filtrationOf y.q.G).map basisRows)

private theorem isFiltrationOracle_answering : IsFiltrationOracle answering := fun X =>
  ⟨(filtrationOf X.G).map basisRows, by rw [answering, ← X.bitsOf_query, read_bitsOf]; rfl,
    List.forall_mem_map.2 fun W _ => isHNF_basisRows W, X.hasFiltration_iff.2 (map_listSpan_basisRows _)⟩

/-- The oracle for programs is the oracle for texts: it answers by a solution of `filtrationProblem`. -/
public theorem isFiltrationOracle_iff {answer} : IsFiltrationOracle answer ↔ ∀ X : ModuleLattice,
    ∃ Y, filtrationProblem.IsSolution X.query Y ∧ answer (bitsOf X.data) = bitsOf (Y.map basisRows) := by
  refine ⟨fun h X => ⟨_, (sol_iff X.valid).2 rfl, X.bitsOf_query ▸ h.answer X⟩, fun h X => ?_⟩
  obtain ⟨_, canonical, spelt⟩ := h X
  obtain rfl := (sol_iff X.valid).1 canonical
  exact ⟨_, spelt, List.forall_mem_map.2 fun W _ => isHNF_basisRows W, X.hasFiltration_iff.2 (map_listSpan_basisRows _)⟩

public theorem exists_filtrationOracle : FiltrationOraclesExist := ⟨_, isFiltrationOracle_answering⟩

private theorem nextLetter_answering :
    nextLetter answering = reply (sending fun y => filtrationOf y.q.G) := by
  funext log q
  rw [nextLetter, reply, answering]
  cases (read (pending log).1 : Option FiltQuery) <;> rfl

private theorem map_bitsOf_query (l : List ModuleLattice) : (l.map (·.query)).map bitsOf = l.map (bitsOf ·.data) :=
  (List.map_map ..).trans (List.map_congr_left fun X _ => X.bitsOf_query)

private theorem exists_moduleLattices {l : List FiltQuery} (all : ∀ y ∈ l, filtrationProblem.IsInstance y) :
    ∃ l' : List ModuleLattice, l'.reverse.map (·.query) = l :=
  ⟨(l.attach.map fun y => .ofValid (all y y.2).1 (all y y.2).2).reverse, by
    rw [List.reverse_reverse, List.map_map]
    exact List.attach_map_subtype_val l⟩

/-- From a program that executes a text to its runs. -/
private theorem exists_of_withOracle {α γ β : Type} [Enc α] [Enc γ] [Enc β] {P C j T} {x : α} {t : Alg filtSig γ}
    {ok Q d} {good : γ → Prop} (h : WithOracle P C j T x t ok Q d good) {allowed} {good' : β → Prop}
    {steps : ℝ} (time : (T * (bitSize x + 2) ^ C : ℕ) ≤ steps)
    (outputs : ∀ y, good y → ∃ y', good' y' ∧ enc y' = enc y)
    (queries : ∀ l : List ModuleLattice, l.length ≤ Q → (∀ m, (l.map (·.n)).count m ≤ d m) →
      (∀ X ∈ l, ok X.query ∧ bitSize X.data ≤ (j * (bitSize x + 2)) ^ C) →
      ∀ o, t.Shown (.queries filtAns) (l.reverse.map (·.query)) (some o) → allowed l) :
    ∃ b, SurelyWithFiltrationOracle P x steps allowed fun y => good' y ∧ bitSize y < b := by
  obtain ⟨⟨executes, b, halts⟩, few⟩ := h.2 (filtrationOf ·.q.G) fun _ inst => (sol_iff inst.1).2 rfl
  have asks : AsksInBits _ P x (hearing t) _ fun y => good y ∧ bitSize y < b := ⟨executes, b, fun N late =>
    le_antisymm (Tape.mean_le fun _ => by split <;> simp) ((halts N late).ge.trans (OracleLaw.prob_mono
      fun _ ⟨silent, y, isGood, spelt⟩ => ⟨silent, y, ⟨isGood, by simpa using spelt.length_le⟩, spelt⟩))⟩
  refine ⟨b, fun answer oracle => ?_⟩
  refine ((asks.imp time fun _ => id).asked (next := nextLetter answer)
    (fine := fun l => ∃ l' : List ModuleLattice, allowed l' ∧ l = l'.map (·.query)) (fun l o shown => ?_)
    fun log q l ⟨l', _, same⟩ known => ?_).imp fun m runs N late => ?_
  rotate_right
  · refine le_antisymm (Tape.mean_le fun _ => by split <;> simp) ((runs N late).ge.trans ?_)
    refine OracleLaw.prob_mono fun r ⟨silent, ⟨y, ⟨isGood, short⟩, spelt⟩, _, ⟨l, fine, rfl⟩, listed⟩ => ?_
    obtain ⟨y', isGood', code⟩ := outputs y isGood
    have same : bitsOf y' = bitsOf y := congrArg BinaryTree.prefixCode code
    exact ⟨silent, ⟨y', ⟨isGood', (congrArg List.length same).trans_lt short⟩, by rwa [Says, same]⟩, l, fine,
      listed.trans (map_bitsOf_query l)⟩
  · obtain ⟨count, each, all⟩ := few l o (shown_of_hearing shown)
    obtain ⟨l, rfl⟩ := exists_moduleLattices fun y mem => (all y mem).1
    refine ⟨l, queries l (by simpa using count) (fun m => ?_) (fun X mem => ?_) o (shown_of_hearing shown), by simp⟩
    · simpa [List.map_map, Function.comp_def] using each m
    · exact (all _ (List.mem_map_of_mem (List.mem_reverse.2 mem))).2.imp_right (congrArg _ X.bitsOf_query).ge.trans
  · rw [nextLetter, reply]
    cases fetch : bit q
    · obtain ⟨_, mem, sent⟩ := List.mem_map.1 (known fetch)
      obtain ⟨X, -, rfl⟩ := List.mem_map.1 (same ▸ mem)
      rw [← sent, read_bitsOf]
      exact congrArg (fun s => word 64 (bitsOf s[(pending log).2.length]?)) (oracle.answer X)
    · rfl

private theorem SurelyWithFiltrationOracle.imp {α β : Type} [Enc α] [Enc β] {P} {x : α} {T T' allowed}
    {good good' : β → Prop} (h : SurelyWithFiltrationOracle P x T allowed good) (time : T ≤ T')
    (outputs : ∀ y, good y → good' y) :
    SurelyWithFiltrationOracle P x T' allowed good' := fun answer oracle => (h answer oracle).imp fun _ runs N late =>
  le_antisymm (Tape.mean_le fun _ => by split <;> simp) ((runs N (time.trans late)).ge.trans (OracleLaw.prob_mono
    fun _ run => ⟨run.1, run.2.1.imp fun y => .imp_left (outputs y), run.2.2⟩))

private theorem SurelyWithFiltrationOracle.allow {α β : Type} [Enc α] [Enc β] {P} {x : α} {T allowed allowed'}
    {good : β → Prop} (h : SurelyWithFiltrationOracle P x T allowed good) (queries : ∀ l, allowed l → allowed' l) :
    SurelyWithFiltrationOracle P x T allowed' good := fun answer oracle => (h answer oracle).imp fun _ runs N late =>
  le_antisymm (Tape.mean_le fun _ => by split <;> simp) ((runs N late).ge.trans (OracleLaw.prob_mono
    fun _ run => ⟨run.1, run.2.1, run.2.2.imp fun l => .imp_left (queries l)⟩))

/-- Only the written form of the queries counts. -/
private theorem SurelyWithFiltrationOracle.written {α β : Type} [Enc α] [Enc β] {P} {x : α} {T} {good : β → Prop}
    {l : List ModuleLattice} (h : SurelyWithFiltrationOracle P x T (·.map (·.query) = l.map (·.query)) good) :
    SurelyWithFiltrationOracle P x T (· = l) good := fun answer oracle => (h answer oracle).imp fun _ runs N late =>
  le_antisymm (Tape.mean_le fun _ => by split <;> simp) ((runs N late).ge.trans (OracleLaw.prob_mono
    fun _ ⟨silent, output, _, same, listed⟩ => ⟨silent, output, l, rfl, listed.trans (by
      rw [← map_bitsOf_query, ← map_bitsOf_query, same])⟩))

/-- There is a run, so there are queries that are allowed. -/
private theorem SurelyWithFiltrationOracle.exists_allowed {α β : Type} [Enc α] [Enc β] {P} {x : α} {T allowed}
    {good : β → Prop} (h : SurelyWithFiltrationOracle P x T allowed good) : ∃ l, allowed l := by
  obtain ⟨_, runs⟩ := h _ isFiltrationOracle_answering
  by_contra none
  have never := (runs _ (Nat.le_ceil T)).ge.trans
    (OracleLaw.prob_mono (B := ⊥) fun _ ⟨_, _, l, fine, _⟩ => none ⟨l, fine⟩)
  exact one_pos.not_ge (never.trans (Tape.mean_le fun _ => by simp))

/-- The run that can occur uses no coin, so it is the run against every oracle that sends the letters. -/
private theorem SurelyWithFiltrationOracle.run {α β : Type} [Enc α] [Enc β] {P} {x : α} {T allowed} {good : β → Prop}
    (h : SurelyWithFiltrationOracle P x T allowed good) : WithFiltrationOracle P x T allowed good := by
  obtain ⟨_, runs⟩ := h _ isFiltrationOracle_answering
  have classical := OracleLaw.classical_of_mean_ne_zero ((runs _ (Nat.le_ceil T)).trans_ne one_ne_zero)
  refine ⟨classical, fun answer oracle => (h answer oracle).imp fun m runs N late 𝒪 sends r run => ?_⟩
  obtain ⟨_, r', run', halted, occurs, holds⟩ := OracleLaw.exists_run ((runs N late).trans_ne one_ne_zero)
  have same : r' ∈ runsWith P [(wordsOf x).length] N (wordsOf x) 𝒪 m := by
    refine runsWith_agree run' ?_
    rintro (_ | _ | ⟨⟨⟩⟩) q a t part
    · have coin : Transcript.log (⟨none, q, a⟩ :: t) <:+ r'.side.log := part.filterMap _
      rw [holds.1] at coin
      exact (List.cons_ne_nil _ _ (List.suffix_nil.1 coin)).elim
    · exact (sends t q).trans ((PMF.mem_support_pure_iff ..).1 (OracleLaw.possible_of_chance occurs part)).symm
  obtain ⟨_, only, -⟩ := runsWith_classical classical _ N _ 𝒪 m
  obtain rfl := (List.mem_singleton.1 (only ▸ run)).trans (List.mem_singleton.1 (only ▸ same)).symm
  exact ⟨halted, holds⟩

/-! ## Texts with the filtration oracle -/

section
variable {β : Type} {t : Alg filtSig β} {queries : List ModuleLattice} {y : β}

private theorem returnsAfter_iff :
    ReturnsAfter t queries y ↔ t.Shown (.queries filtAns) (queries.reverse.map (·.query)) (some y) := by
  have valid := List.forall_mem_map.2 fun (X : ModuleLattice) (_ : X ∈ queries.reverse) => X.valid
  refine ((exists_congr fun _ => and_congr_right' (by rw [List.map_reverse, List.reverse_inj, eq_comm])).trans
    (shown_queries_iff (l := queries.reverse.map (·.query))).symm).trans ?_
  constructor <;> refine Shown.mono_on (good := FiltQuery.Valid) (fun _ _ _ => id) ?_ valid <;>
    rintro q - _ o all ⟨rfl, answered⟩
  exacts [⟨rfl, fun a mem => (sol_iff (all q (.head _))).1 (answered a mem)⟩,
    ⟨rfl, fun a mem => (sol_iff (all q (.head _))).2 (answered a mem)⟩]

/-- A text has at most one execution with the filtration oracle. -/
private theorem shown_unique {l l' y'} (h : t.Shown (.queries filtAns) l (some y))
    (h' : t.Shown (.queries filtAns) l' (some y')) : l' = l ∧ y' = y := by
  induction h using Shown.induction generalizing l' with
  | pure => exact shown_pure.1 h'
  | ask call => exact ⟨h'.1.trans call.1.symm, (h'.2 _ rfl).trans (call.2 _ rfl).symm⟩
  | note noted => exact ⟨Eq.trans h' (Eq.symm noted), rfl⟩
  | bind _ _ first rest =>
    obtain ⟨_, _, _, first', rest', rfl⟩ := shown_bind.1 h'
    obtain ⟨rfl, rfl⟩ := first first'
    exact (rest rest').imp_left (congrArg _)
  | last _ one =>
    obtain ⟨_, _, _, one', rest', rfl⟩ := shown_bind.1 (shown_round.1 h')
    obtain ⟨rfl, rfl⟩ := one one'
    obtain ⟨rfl, rfl⟩ := shown_pure.1 rest'
    simp
  | more _ _ one rest =>
    obtain ⟨_, _, _, one', rest', rfl⟩ := shown_bind.1 (shown_round.1 h')
    obtain ⟨rfl, rfl⟩ := one one'
    exact (rest rest').imp_left (congrArg _)

/-- A part of a text that asks nothing shows nothing. -/
private theorem shown_bind_silent {γ : Type} {k : β → Alg filtSig γ} (silent : ∀ y, (k y).Asks filtAns ⊥) {l z} :
    (t.bind k).Shown (.queries filtAns) l (some z) ↔
      ∃ y, t.Shown (.queries filtAns) l (some y) ∧ (k y).Out filtAns z := by
  have empty {y l} (rest : (k y).Shown (.queries filtAns) l (some z)) : l = [] :=
    List.eq_nil_iff_forall_not_mem.2 fun q mem => silent y q (rest.asked mem)
  refine ⟨fun run => ?_, fun ⟨y, first, out⟩ => ?_⟩
  · obtain ⟨_, y, _, first, rest, rfl⟩ := shown_bind.1 run
    exact ⟨y, by rwa [empty rest, List.append_nil], rest.out Display.answers_queries⟩
  · obtain ⟨_, rest⟩ := Out.exists_shown (D := .queries filtAns) (fun _ => ⟨[], rfl⟩)
      (out.mono fun q _ answer => ⟨[q], rfl, by rintro _ ⟨⟩; exact answer⟩)
    simpa [empty rest] using first.bind rest

private theorem shown_of_step_bind {γ : Type} [Enc β] {k : β → Alg filtSig γ} {mark l z}
    (run : ((Alg.step mark y).bind k).Shown (.queries filtAns) l (some z)) :
    (k y).Shown (.queries filtAns) l (some z) := by
  obtain ⟨quiet, _, _, first, rest, rfl⟩ := shown_bind.1 run
  obtain rfl := out_step.1 (first.out Display.answers_queries)
  obtain rfl : quiet = [] := List.eq_nil_iff_forall_not_mem.2 fun q mem => Asks.step (ok := ⊥) q (first.asked mem)
  exact rest

/-- An execution in which only `known` queries are answered. -/
private theorem exists_shown_known {known : FiltQuery → Prop} (out : t.Out (fun q a => filtAns q a ∧ known q) y) :
    ∃ l, t.Shown (.queries filtAns) l (some y) ∧ ∀ q ∈ l, known q := by
  obtain ⟨l, run⟩ := Out.exists_shown
    (D := ⟨fun q l o => (Display.queries filtAns).call q l o ∧ known q, (Display.queries filtAns).note⟩)
    (fun _ => ⟨[], rfl⟩) (out.mono fun q _ answer => ⟨[q], ⟨rfl, by rintro _ ⟨⟩; exact answer.1⟩, answer.2⟩)
  refine ⟨l, Shown.mono (by exact fun _ _ _ => And.left) (by exact fun _ _ _ => id) run,
    run.forall_mem (ans := ⊤) (fun _ _ _ _ => trivial) ?_ ?_⟩
  · rintro q - _ _ ⟨⟨rfl, -⟩, isKnown⟩
    simpa
  · rintro _ _ _ rfl
    nofun

variable {α : Type} [Enc α] [Enc β] {P C j T} {x : α} {ok Q d good} (h : WithOracle P C j T x t ok Q d good)
include h

/-- The program asks the queries of the text. -/
private theorem asksAs {steps : ℝ} (time : (T * (bitSize x + 2) ^ C : ℕ) ≤ steps) (run : ReturnsAfter t queries y) :
    SurelyWithFiltrationOracle P x steps (· = queries) good := by
  obtain ⟨_, runs⟩ := exists_of_withOracle h time (allowed := (·.map (·.query) = queries.map (·.query)))
    (fun y isGood => ⟨y, isGood, rfl⟩) fun l _ _ _ _ other => by
      simpa only [List.map_reverse, List.reverse_inj] using (shown_unique (returnsAfter_iff.1 run) other).1
  exact runs.written.imp le_rfl fun _ => And.left

private theorem exists_returnsAfter : ∃ queries y, ReturnsAfter t queries y ∧ queries.length ≤ Q ∧
    (∀ m, (queries.map (·.n)).count m ≤ d m) ∧
      ∀ X ∈ queries, ok X.query ∧ bitSize X.data ≤ (j * (bitSize x + 2)) ^ C := by
  obtain ⟨_, runs⟩ := exists_of_withOracle h le_rfl (good' := ⊤) (fun y _ => ⟨y, trivial, rfl⟩)
    fun l count each all o run =>
      (⟨o, returnsAfter_iff.2 run, .intro count (.intro each all)⟩ : ∃ y, ReturnsAfter t l y ∧ _ ∧ _ ∧ _)
  exact runs.exists_allowed

omit h in
private theorem computesText (h : WithOracle P C j T x t ok Q d (t.Out filtAns)) {steps : ℝ}
    (time : (T * (bitSize x + 2) ^ C : ℕ) ≤ steps) : ComputesText P x steps t := fun _ _ run =>
  (asksAs h time run).imp le_rfl fun _ out => out.det ((returnsAfter_iff.1 run).out Display.answers_queries)

end

/-! ## Construction 11.13 -/

section
variable {r n J : ℕ} {q : Given r} {τ : Fin r → ℚ} {R : ℚ}
  {reduce : ∀ {g : ℕ}, Matrix (Fin g) (Fin g) ℚ → Matrix (Fin g) (Fin g) ℤ}

/-- All queries are asked in the instructions 1 to 5. -/
private theorem shown_decodeBy {routine : ∀ {g : ℕ}, Matrix (Fin g) (Fin g) ℚ → Alg filtSig (Matrix (Fin g) (Fin g) ℤ)}
    (silent : ∀ g (G : Matrix (Fin g) (Fin g) ℚ), (routine G).Asks filtAns ⊥) {l y} :
    (decodeBy n q τ R J routine).Shown (.queries filtAns) l (some y) ↔ ∃ p,
      (decodeLoop n q τ R J).Shown (.queries filtAns) l (some p) ∧
        p.elim (fun p => (decodeLastBy n q τ R routine p.1 p.2).Out filtAns y) (y = ·) := by
  refine (shown_bind_silent ?_).trans (exists_congr (by rintro (_ | _) <;> rfl))
  rintro (p | _)
  · walk [decodeLastBy, silent]
  · exact .pure

/-- The instructions 6 and 7 end. -/
private theorem exists_out_decodeLastBy (F D) :
    ∃ y, (decodeLastBy (S := filtSig) n q τ R (fun G => .pure (reduce G)) F D).Out filtAns y := by
  have enumerates {g} (Γ : Matrix (Fin g) (Fin g) ℚ) (c) : ∃ l, (enumerateNear Γ c R).Out filtAns l := by
    rw [enumerateNear]
    generalize ([0] : List (Fin g → ℤ)) = families
    induction (List.finRange g).reverse generalizing families with
    | nil => exact ⟨_, .stop rfl⟩
    | cons i _ ih => exact (ih _).imp fun _ => .more ⟨_, out_step.2 rfl, rfl⟩
  simp only [decodeLastBy, bind_eq, out_bind, out_step, exists_eq_left, out_ite, pure_eq, out_pure]
  split_ifs
  exacts [⟨_, rfl⟩, (enumerates _ _).elim fun l out => ⟨_, l, out, rfl⟩]

end

section
variable {Λ : ModuleLattice} {t : Fin Λ.r → ℚ} {R : ℚ} {J : ℕ} {queries : List ModuleLattice} {y}
  {reduce : ∀ {g : ℕ}, Matrix (Fin g) (Fin g) ℚ → Matrix (Fin g) (Fin g) ℤ}

/-- With other reduced bases the queries are the same. -/
private theorem exists_listDecoding_of_decode (h : ReturnsAfter (decode Λ.n Λ.query.q t R J) queries y) :
    ∃ y', ReturnsAfter (listDecoding reduce Λ t R J) queries y' := by
  obtain ⟨p | y', looped, -⟩ := (shown_decodeBy fun _ _ => .none).1 (returnsAfter_iff.1 h)
  · exact (exists_out_decodeLastBy p.1 p.2).imp fun _ last =>
      returnsAfter_iff.2 ((shown_decodeBy fun _ _ => .pure).2 ⟨_, looped, last⟩)
  · exact ⟨y', returnsAfter_iff.2 ((shown_decodeBy fun _ _ => .pure).2 ⟨_, looped, rfl⟩)⟩

/-- With the bases that the algorithm of [LLL82] returns the output is the same, too. -/
private theorem decode_of_listDecoding (h : ReturnsAfter (listDecoding lllRat Λ t R J) queries y) :
    ReturnsAfter (decode Λ.n Λ.query.q t R J) queries y := by
  obtain ⟨p, looped, last⟩ := (shown_decodeBy fun _ _ => .pure).1 (returnsAfter_iff.1 h)
  refine returnsAfter_iff.2 ((shown_decodeBy fun _ _ => .none).2 ⟨p, looped, ?_⟩)
  obtain p | _ := p
  · obtain ⟨_, gram, U, reduced, rest⟩ := last
    obtain rfl := out_step.1 gram
    exact ⟨_, gram, U, (out_lllText ((isGram_vecsOf Λ.valid.posDef).basisOf _).posDef).2 reduced, rest⟩
  · exact last

/-- For `J = 1` instruction 6 is not reached. -/
private theorem decode_of_listDecoding_one (hR : 0 < R) (h : ReturnsAfter (listDecoding reduce Λ t R 1) queries y) :
    ReturnsAfter (decode Λ.n Λ.query.q t R 1) queries y := by
  obtain ⟨p, looped, last⟩ := (shown_decodeBy fun _ _ => .pure).1 (returnsAfter_iff.1 h)
  refine returnsAfter_iff.2 ((shown_decodeBy fun _ _ => .none).2 ⟨p, looped, ?_⟩)
  obtain p | _ := p
  · obtain ⟨_, hq, hΛ⟩ := Λ.exists_realizes
    have H := hq.decodeData_sqrt hΛ le_rfl hR
    have := H.neZero
    exact absurd ((decodeLoop_sure H _ (looped.out Display.answers_queries)).two_le (Nat.succ_pos _)) (by omega)
  · exact last

private theorem ReturnsAfter.decodes (reduces : ReducesBases reduce) (hR : 0 < R) (hJ : 1 ≤ J)
    (h : ReturnsAfter (listDecoding reduce Λ t R J) queries y) :
    ListsOrDense Λ t √R (decodingRatio J * √R) y ∧ (decodingRatio J * √R < minNormalizedDet (spannedLattice Λ.b) →
      ∃ list, y = .inl list ∧ (list.length : ℝ) ≤ (1 + 2 / decodingRatio J) ^ (J - 1)) :=
  (Λ.decodes t hR hJ (fun g G pos => .pure (reduces g G pos).1) y
    ((returnsAfter_iff.1 h).out Display.answers_queries)).imp_left (by cases y <;> exact id)

end

private theorem areDecodingQueries {n k J bits} {l : List ModuleLattice} (each : ∀ m, (l.map (·.n)).count m ≤ 1)
    (all : ∀ X ∈ l, IsDecodingQuery n k J X.query ∧ bitSize X.data ≤ bits) : AreDecodingQueries n k J bits l :=
  ⟨List.nodup_iff_count_le_one.2 each, fun X mem => ⟨(all X mem).2, X.query_k ▸ (all X mem).1.2.2⟩⟩

public theorem theorem_11_14 : Theorem_11_14 := by
  obtain ⟨_, C, h⟩ := exists_listDecoder
  refine ⟨C, fun reduce reduces Λ t R J hR hJ => ?_, lllRat, _, fun _ _ => lllRat_spec, fun Λ t R J hR hJ _ _ run =>
    computesText (h Λ t R J hR hJ) (by simp) _ _ (decode_of_listDecoding run)⟩
  obtain ⟨queries, _, run, -, each, all⟩ := exists_returnsAfter (h Λ t R J hR hJ)
  obtain ⟨y, run⟩ := exists_listDecoding_of_decode (reduce := reduce) run
  have ⟨output, list⟩ := run.decodes reduces hR hJ
  exact ⟨queries, y, run, output, list, areDecodingQueries each (by simpa using all)⟩

/-- The bounds in `β + 2` are bounds in `β`. -/
private theorem WithFiltrationOracle.in_bits {α α' β : Type} [Enc α] [Enc α'] [Enc β] {P} {x : α × α'} {T : ℝ} {C n k J}
    {good : β → Prop} (pos : 0 ≤ T) (h : SurelyWithFiltrationOracle P x (T * (bitSize x + 2 : ℕ) ^ C)
      (AreDecodingQueries n k J ((bitSize x + 2) ^ C)) good) :
    WithFiltrationOracle P x (T * bitSize x ^ (2 * C)) (AreDecodingQueries n k J (bitSize x ^ (2 * C))) good := by
  have le : (bitSize x + 2) ^ C ≤ bitSize x ^ (2 * C) :=
    (Nat.pow_le_pow_left (by nlinarith [two_le_bitSize (x := x)]) C).trans_eq (pow_mul ..).symm
  exact ((h.imp (mul_le_mul_of_nonneg_left (mod_cast le) pos) fun _ => id).allow fun _ =>
    .imp_right fun all X mem => (all X mem).imp_left (·.trans le)).run

public theorem statement_listDecoding : Statement_listDecoding := by
  obtain ⟨_, C, h⟩ := exists_listDecoderInRows
  refine ⟨_, 2 * C, fun Λ t R J hR hJ => .in_bits (by positivity) ((exists_of_withOracle (h Λ t R J hR hJ) (by simp)
    (fun y good => ⟨y, good, rfl⟩) fun _ _ each all _ _ => areDecodingQueries each (by simpa using all)).elim
      fun _ run => run.imp le_rfl ?_)⟩
  rintro _ ⟨⟨l | W, ⟨output, list⟩, rfl⟩, -⟩
  · simp only [Sum.map_inl, List.map_id]
    exact ⟨output, fun lt => have ⟨_, e, few⟩ := list lt; ⟨l, rfl, Sum.inl.inj e ▸ few⟩⟩
  · have same : sublattice Λ.b (basisRows W) = latOf Λ.b W := by rw [sublattice_eq, listSpan_basisRows]
    refine ⟨⟨fun zero => output.1 ?_, same ▸ output.2⟩, fun lt => (list lt).elim fun _ e => nomatch e.1⟩
    exact Λ.isGram.latOf_injective ((same.symm.trans zero).trans (Submodule.map_bot _).symm)

private theorem out_of_no_query {S : Interface} {α : Type} {t : Alg S α} {ans l a}
    (h : t.Shown (.queries ans) l (some a)) (none : l = []) : t.Out ⊥ a := by
  induction h using Shown.induction with
  | pure | note => rfl
  | ask call => cases call.1.symm.trans none
  | bind _ _ first rest => exact ⟨_, first (List.append_eq_nil_iff.1 none).1, rest (List.append_eq_nil_iff.1 none).2⟩
  | last _ one => exact .stop (one none)
  | more _ _ one rest => exact (one (List.append_eq_nil_iff.1 none).1).more (rest (List.append_eq_nil_iff.1 none).2)

/-- Construction 11.13 asks a query. -/
private theorem not_out_decode {r n : ℕ} {q : Given r} {τ R J y} : ¬(decode n q τ R J).Out ⊥ y := by
  rintro ⟨_, ⟨X, -, looped⟩, -⟩
  refine Sure.loop (P := ⊥) (fun p => p.1 ≠ []) (by simp) ?_ _ looped
  rintro ⟨_ | _, _⟩ more
  · exact (more rfl).elim
  · rintro _ ⟨_, ⟨_, -, _, ⟨_, answered, -⟩, -⟩, -⟩
    exact answered.elim

public theorem corollary_11_15 : Corollary_11_15 := by
  obtain ⟨s, C, h⟩ := exists_uniqueDecoder
  refine ⟨s.oracle, C, fun reduce reduces Λ t R hR => ⟨?_, fun _ _ run =>
    computesText (h Λ t R hR) (by simp) _ _ (decode_of_listDecoding_one hR run)⟩⟩
  obtain ⟨_ | ⟨X, _ | _⟩, _, run, count, -, all⟩ := exists_returnsAfter (h Λ t R hR)
  · exact (not_out_decode (out_of_no_query (returnsAfter_iff.1 run) rfl)).elim
  · obtain ⟨y, run⟩ := exists_listDecoding_of_decode (reduce := reduce) run
    have ⟨⟨degree, rank⟩, short⟩ := all X (.head _)
    have two : decodingRatio 1 = 2 := QL.vJ_one
    exact ⟨X, y, run, degree, X.query_k ▸ rank, by simpa using short,
      by simpa [two] using run.decodes reduces hR le_rfl⟩
  · simp at count

/-- The algorithm of Corollary 11.17 asks `Λ` and then what Construction 11.13 asks for the radius that it returns. -/
private theorem shown_decodeBelow {Λ : ModuleLattice} {t : Fin Λ.r → ℚ} {γ : ℚ} (hγ : 1 < γ) {l o}
    (run : (decodeBelow Λ.n Λ.query.q t γ).Shown (.queries filtAns) l (some o)) :
    0 < o.1 ∧ ∃ others y, l = Λ.query :: others ∧
      (decode Λ.n Λ.query.q t o.1 (leastListIndex γ)).Shown (.queries filtAns) others (some y) := by
  obtain ⟨_, x, others, radius, rest, rfl⟩ := shown_bind.1 run
  obtain ⟨y, decoded, rfl⟩ := shown_map.1 rest
  obtain ⟨pos, index⟩ := sure_radiusBelow hγ x (radius.out Display.answers_queries)
  obtain ⟨_, _, quiet, ⟨rfl, -⟩, silent, rfl⟩ := shown_bind.1 radius
  obtain rfl : quiet = [] := List.eq_nil_iff_forall_not_mem.2 fun q mem =>
    Asks.step_bind (ok := fun _ => False) (.bind asks_searchJ fun _ _ => by exact .step_bind .pure) q (silent.asked mem)
  exact ⟨pos, others, y, rfl, index ▸ decoded⟩

public theorem corollary_11_17 : Corollary_11_17 := by
  obtain ⟨s, C, h⟩ := exists_asksBelow
  refine ⟨s.oracle, C, fun Λ t γ J hγ least => ?_⟩
  obtain rfl : leastListIndex γ = J := least.csInf_eq
  obtain ⟨l, o, run, -, -, all⟩ := exists_returnsAfter (h Λ t γ hγ)
  replace run := returnsAfter_iff.1 run
  obtain ⟨far, nodup, lists, few, -⟩ := Λ.sure_decodeBelow t hγ o (run.out Display.answers_queries)
  obtain ⟨pos, _, y, split, decoded⟩ := shown_decodeBelow hγ run
  obtain ⟨X, others, order, first, rfl⟩ := List.map_eq_cons_iff.1 split
  obtain rfl := List.reverse_eq_iff.1 order
  obtain ⟨passedOn, looped, -⟩ := (shown_decodeBy fun _ _ => .none).1 decoded
  obtain ⟨_, hq, hΛ⟩ := Λ.exists_realizes
  obtain ⟨a, degree⟩ := Λ.pow_two
  refine ⟨o.1, o.2, others.reverse, passedOn, returnsAfter_iff.2 (by rwa [List.reverse_reverse]),
    computesText (h Λ t γ hγ) (by simp) _ _ (returnsAfter_iff.2 (by simpa [first] using run)),
    far, ⟨nodup, lists⟩, few, by rw [bitSize, ← Λ.bitsOf_query, ← first, X.bitsOf_query]; exact (all X (by simp)).2,
    areDecodingQueries (fun m => ?_) fun Y other => ⟨decode_asks (hq.decodeData_sqrt hΛ (vJLt_leastJ hγ).1 pos) _
      (decoded.asked (List.mem_map_of_mem (List.mem_reverse.1 other))),
      (all Y (by simp [List.mem_reverse.1 other])).2⟩⟩
  rw [List.map_reverse, List.count_reverse]
  have counted (l : List ModuleLattice) : (((l.map (·.n)).count m : ℕ) : ENNReal) =
      ((l.map (·.query)).map fun y => if y.n = m then 1 else 0).sum := by
    induction l <;> simp_all [List.count_cons, add_comm, ModuleLattice.query]
  exact_mod_cast (counted others).trans_le
    ((le_self_add.trans decoded.sum_le_wp).trans (decode_calls_le_one degree _ _ _ _ _ m))

open Matrix in
private theorem isGivenIn {ι : Type} [Fintype ι] {n r : ℕ} [NeZero n] {X : Given r} {b Λ}
    (h : X.Realizes b Λ (zetaVec ι n)) : IsGivenIn X b := by
  refine ⟨h.gram_eq, fun x i => funext fun j => (congrArg (· (i, j)) (h.zeta x)).trans ?_⟩
  have entry (l : Fin n) : shiftMatrix n j l = if l = j - 1 then if j = 0 then -1 else 1 else 0 := by
    have := l.2
    have := j.2
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    simp only [shiftMatrix, of_apply, Fin.ext_iff, Fin.coe_sub_one, Fin.val_zero]
    grind
  simp only [zetaVec_apply, mulVec, dotProduct, map_apply, entry]
  split_ifs <;> simp [pt_apply, apply_ite (Rat.cast (K := ℝ))]

private theorem isDecoding {d m n q : ℕ} [NeZero n] {A : ModuleLWE.Rows (m * d) n} {u ω ϱ c y}
    (good : IsAnswer q A u ω ϱ c y) : ModuleLWE.IsDecoding q ω A u ϱ c y := by
  obtain l | l := y
  · simp only [ModuleLWE.IsDecoding, Sum.elim_inl, ModuleLWE.solves_iff]
    exact good
  · exact ⟨fun p mem => ModuleLWE.solves_iff.2 (good.1 p mem), good.2⟩

open MLWE in
public theorem corollary_12_2_detailed : Corollary_12_2_detailed := by
  obtain ⟨s, C, h⟩ := exists_solutions
  refine ⟨s.oracle, C, fun a d m q A u ωsq J R hd hm hq hω hJ hR => ?_⟩
  intro β
  have solves := h a d m q A u ωsq J R hd hm hq hω hJ hR
  have := NeZero.mk (by omega : q ≠ 0)
  have pos : (0 : ℝ) < ωsq := mod_cast one_pos.trans_le hω
  have realizes := realizes_givenA (matOfRows q A) (sqrt_pos.2 pos).ne' (sq_sqrt pos.le)
  obtain ⟨queries, _, run, -, each, all⟩ := exists_returnsAfter solves
  obtain ⟨_, solved, -⟩ := shown_map.1 (returnsAfter_iff.1 run)
  obtain ⟨_, decoded, -⟩ :=
    (shown_bind_silent fun _ => .step).1 (shown_of_step_bind (shown_of_step_bind (shown_of_step_bind solved)))
  obtain ⟨passedOn, looped, -⟩ := (shown_decodeBy fun _ _ => .none).1 decoded
  refine ⟨_, _, _, residues (Negacyclic.reduceVector q (Negacyclic.ofRows u)), queries, passedOn, isGivenIn realizes,
    ?_, by simp only [ModuleLWE.reduce_eq, modQ_residues], ?_, returnsAfter_iff.2 looped,
    areDecodingQueries each (by simpa using all), (asksAs solves (by simp [β]) run).imp le_rfl ?_⟩
  · rw [ModuleLWE.reduceMatrix_eq, ModuleLattices.lat_eq_latOf, realizes.lat_eq]
    exact (Submodule.span_eq (latA _ _)).symm
  · refine ((pt_vecsA ..).trans (realize_target ..)).trans ?_
    ext ⟨_ | _, _⟩ <;> simp [ModuleLWE.scaledPoint, MLWE.point, weight, ModuleLWE.coefficient, residues]
    exacts [.inr rfl, rfl]
  · exact fun _ => isDecoding

open MLWE P01.ModuleLWE in
public theorem corollary_12_2 : Corollary_12_2 := by
  obtain ⟨s, C, h⟩ := exists_solutionsOverRings
  refine ⟨s.oracle, 2 * C, fun a d m q A u ωsq J R hd hm hq hω hJ hR => .in_bits (by positivity)
    ((exists_of_withOracle (h a d m q A u ωsq J R hd hm hq hω hJ hR) (by simp) ?_ fun _ _ each all _ _ =>
      areDecodingQueries each (by simpa using all)).elim fun _ run => run.imp le_rfl fun _ => And.left)⟩
  rintro _ ⟨z, good, rfl⟩
  have := NeZero.mk (by omega : q ≠ 0)
  have pos : (0 : ℝ) < ωsq := mod_cast one_pos.trans_le hω
  refine ⟨z, IsDecoding.decodes (isDecoding (isAnswer_rows (sqrt_pos.2 pos).ne' (sq_sqrt pos.le) ?_)), enc_answerRows z⟩
  rwa [matOfRows_table, modQ_residues]

/-- The program accepts what Verify accepts. -/
private theorem isAccepted_iff {V C} (verifies : IsVerify V C) {e : Answered} : IsAccepted V C e ↔ e.Passes := by
  have written (X : ModuleLattice) (o : X.Output) : Maps V C (X.data, o) true ↔ Maps V C (X.query, o) true :=
    (X.enc_query ▸ .rfl : Maps V C (enc X.data ⫶ enc o) true ↔ Maps V C (enc X.query ⫶ enc o) true)
  refine ⟨fun ⟨⟨valid, rank⟩, accepted⟩ => ⟨valid, rank, by_contra fun rejected => ?_⟩, fun ⟨valid, rank, accepted⟩ =>
    ⟨⟨valid, rank⟩, (written (.ofValid valid rank) _).1
      (verifies.accepts ⟨.ofValid valid rank, _⟩ (ModuleLattice.verify_plain _ accepted))⟩⟩
  have refused := verifies.rejects ⟨.ofValid valid rank, ModuleLattice.plain _ e.2⟩ fun accepted =>
    rejected (map_listSpan_basisRows e.2.1 ▸ accepted : valid.Verify e.2.1 e.2.2)
  cases ((written (.ofValid valid rank) _).2 accepted).unique_of_any refused

private theorem listsCertifiedAnswers {V C q₀} (verifies : IsVerify V C) {l : List Answered} (few : l.length ≤ q₀)
    (passes : ∀ e ∈ l, e.Passes) {queries : List ModuleLattice} (among : ∀ X ∈ queries, ∃ e ∈ l, e.1 = X.query) :
    ListsCertifiedAnswers V C q₀ queries (bitsOf l) :=
  ⟨l, few, rfl, among, fun e mem =>
    ⟨(sol_iff (passes e mem).1).2 (passes e mem).eq, (isAccepted_iff verifies).2 (passes e mem)⟩⟩

public theorem theorem_Ba_detailed_of {verify C₀} (theoremA : IsVerifierOfTheoremA verify C₀)
    (verifies : IsVerify verify C₀) : Theorem_Ba_detailed := by
  obtain ⟨_, _, paper⟩ := exists_budgeted
  obtain ⟨x, solver⟩ := feasible_decodingProblem.exists_solver paper.certifies
  have decoding := decoding_of solver paper.certifies
  refine ⟨verify, C₀, theoremA, x.prog, x.verifier, x.C, fun γ hγ => ?_⟩
  obtain ⟨pos, lt, few⟩ := decoding.least γ (mod_cast hγ)
  refine ⟨⟨⟨pos, lt⟩, fun _ hJ => Nat.sInf_le hJ⟩, fun le => few (mod_cast le), fun Λ t κ hκ => ⟨?_, fun o =>
    ((decoding.decodes Λ t γ κ hγ hκ).sound o).imp fun _ => .imp_right fun right yes =>
      have ⟨far, once, mem, few⟩ := right yes; ⟨far, ⟨once, mem⟩, few⟩⟩⟩
  refine (solver.solvesRecording (i := ⟨⟨Λ, t, γ⟩, hγ⟩) paper.certifies hκ (Λ.sure_decodeBelow t hγ)).mono le_rfl ?_
  rintro ⟨y, _⟩ ⟨⟨⟨far, once, mem, few⟩, certified⟩, record, rfl, short, checked⟩
  obtain ⟨_, run, recorded⟩ := exists_shown_known checked.out_recorded
  obtain ⟨-, others, _, rfl, decoded⟩ := shown_decodeBelow hγ run
  obtain ⟨passedOn, looped, -⟩ := (shown_decodeBy fun _ _ => .none).1 decoded
  obtain ⟨others, rfl⟩ := exists_moduleLattices (l := others) fun q mem =>
    have ⟨e, listed, same⟩ := recorded q (.tail _ mem)
    same ▸ ((isAccepted_iff verifies).2 (checked.passes e listed)).1
  exact ⟨⟨⟨far, ⟨once, mem⟩, few⟩, certified⟩, others, passedOn, returnsAfter_iff.2 looped,
    listsCertifiedAnswers verifies short checked.passes fun X asked => recorded _ (by
      obtain other | same := List.mem_append.1 asked
      exacts [.tail _ (List.mem_map_of_mem (List.mem_reverse.2 other)), List.mem_singleton.1 same ▸ .head _])⟩

public theorem theorem_Ba_of (detailed : Theorem_Ba_detailed) : Theorem_Ba := by
  obtain ⟨_, _, _, Q, _, C, h⟩ := detailed
  have feasible := feasible_decodingProblem
  obtain ⟨_, rank, between, -⟩ := feasible.rank
  obtain ⟨P, C', first⟩ := SolvesWithin.exists_first Q C feasible.n_pos (fun i => one_le_two.trans (feasible.two_le i))
    11 feasible.degree rank (between · |>.1) (between · |>.2)
  refine ⟨P, C', fun γ hγ => ?_⟩
  obtain ⟨least, few, decodes⟩ := h γ hγ
  exact ⟨least, few, fun Λ t κ => .of_pos fun _ => first ⟨⟨Λ, t, γ⟩, hγ⟩ _ _ _
    (fun κ hκ => (decodes Λ t κ hκ).1.mono le_rfl fun _ output => output.1.1) κ⟩

section
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ] {x : α} {y : β} (code : enc x = enc y)
include code

private theorem solvesWithin_congr {P κ N} {good : γ → Prop} (h : SolvesWithin P κ x N good) :
    SolvesWithin P κ y N good := (code ▸ h : SolvesWithin P κ (enc y) N good)

private theorem returns_congr {P κ N s} {Φ : (Set γ → ℝ) → Prop} (h : Returns P κ x N s Φ) : Returns P κ y N s Φ :=
  (code ▸ h : Returns P κ (enc y) N s Φ)

private theorem rules_congr {V C b} (h : Rules V C 1 x b) :
    DeterministicTime V y ((bitSize y + 2) ^ C : ℕ) (· = b) := by
  replace h : Rules V C 1 y b := (code ▸ h : Rules V C 1 (enc y) b)
  rwa [Rules, one_mul] at h

end

/-- The program gives the verdicts of Verify. -/
private theorem out_check_iff {V C} (verifies : IsVerify V C) {β : Type} {t : Alg filtSig β} {z b} :
    (check (verdictOf V C) t z).Out ⊤ b ↔ (check (S := noInterface) guarded t z).Out ⊤ b := by
  classical
  have same (e : Answered) b : (verdictOf V C e).Out ⊤ b ↔ (guarded (S := noInterface) e).Out ⊤ b := by
    have verdict {b} (out : (guarded (S := noInterface) e).Out ⊤ b) : b = decide e.Passes :=
      Bool.eq_iff_iff.2 ((sure_guarded e b out).trans decide_eq_true_iff.symm)
    refine .trans (by rw [verdictOf, out_pure, decide_eq_decide.2 (isAccepted_iff verifies)] : _ ↔ b = decide e.Passes)
      ⟨?_, verdict⟩
    rintro rfl
    exact (exists_verdict e).elim fun _ out => verdict out ▸ out
  exact exists_congr fun _ => and_congr_left' (by simp only [out_mapA_iff, same])

private theorem hasLaws {Q stop K O} (executed : ExecutedBy Q stop K) (h : AnswersByExecutions Q O) : HasLaws O K := by
  intro past X
  obtain ⟨μ, law, answer⟩ := h past X
  obtain ⟨μ', law', answer'⟩ := executed.law X
  exact answer.trans (law.unique law' ▸ answer'.symm)

public theorem corollary_9_11_of {verify C₀ program C₁} (theoremA : IsVerifierOfTheoremA verify C₀)
    (verifies : IsVerify verify C₀) (quantum : ComputesFiltration program verify C₁) : Corollary_9_11 := by
  refine ⟨verify, C₀, theoremA, ⟨_, _, quantum⟩, fun Q _ filters => ?_, fun A => ?_⟩
  · obtain ⟨stop, K, executed⟩ := Filtration.exists_executedBy filters verifies
    refine ⟨⟨fun _ => K, fun _ => executed.law⟩, fun O executions β t queries y q₀ hq few run => ?_⟩
    simp only [out_check_iff verifies]
    exact executed.queried_text (returnsAfter_iff.1 run) (List.forall_mem_map.2 fun X _ => ⟨X.valid, X.one_le_k⟩)
      (by simpa using few) hq (hasLaws executed executions)
  by_cases classical : A.classical
  · obtain ⟨V, C', all⟩ := exists_solvesSuited classical
    refine ⟨V, C', fun Q _ filters => ?_⟩
    obtain ⟨stop, K, executed⟩ := Filtration.exists_executedBy filters verifies
    obtain ⟨P, C, h⟩ := all executed
    refine ⟨P, C, fun x T q₀ n k κ good asked hq hn hk hκ runs => ?_⟩
    obtain ⟨m, runs⟩ := runs _ isFiltrationOracle_answering
    unfold letterOracle at runs
    have suits {fine : List FiltQuery → Prop} (imp : ∀ l, asked l → fine (l.map (·.query))) :
        Suits A n k (x, ⟨T⟩, ⟨q₀⟩) good fine := by
      refine ⟨hq, m, (zero_lt_one.trans_le ((nextLetter_answering ▸ runs T le_rfl).ge.trans
        (OracleLaw.prob_mono ?_))).ne'⟩
      rintro r ⟨silent, output, l, ⟨isAsked, count, small⟩, listed⟩
      exact ⟨silent, output, l.map (·.query), ⟨imp l isAsked, by simpa using count,
        List.forall_mem_map.2 fun X mem => ⟨⟨X.valid, X.one_le_k⟩, X.query_k ▸ small X mem⟩⟩,
        listed.trans (map_bitsOf_query l).symm⟩
    obtain ⟨results, laws⟩ := h (x, ⟨T⟩, ⟨q₀⟩) n k κ hn hk hκ
    have ⟨solves, sound⟩ := results good _ (suits (fine := fun l => ∃ l', asked l' ∧ l = l'.map (·.query))
      fun l isAsked => ⟨l, isAsked, rfl⟩)
    have code : enc ((x, UnaryNumber.mk T, UnaryNumber.mk q₀), n, k) = enc ((x, unary T, unary q₀), n, k) := by
      simp only [enc_mk, unary, enc_replicate_unit]
      rfl
    have rules (o : BinaryTree × List Bool) (b) := rules_congr (V := V) (C := C') (b := b)
      (x := (((x, UnaryNumber.mk T, UnaryNumber.mk q₀), n, k), o)) (y := (((x, unary T, unary q₀), n, k), o))
      (congrArg (· ⫶ enc o) code)
    refine ⟨(solvesWithin_congr code solves).mono le_rfl fun o => .imp (.imp_right (.imp_right (rules o _)))
      fun ⟨_, string, few, passes, _, ⟨l, isAsked, same⟩, among⟩ => ⟨l, isAsked, string ▸ listsCertifiedAnswers
        verifies few passes fun X mem => among _ (same ▸ List.mem_map_of_mem mem)⟩,
      fun o => (sound o).imp fun b => .imp_left (rules o b), ?_⟩
    rintro t queries y run rfl rfl
    obtain ⟨law, verdicts⟩ := laws t _ y (returnsAfter_iff.1 run) (suits (by rintro _ rfl; simp))
    refine ⟨fun O executions => returns_congr code (law O (hasLaws executed executions)),
      fun y' record b few checked => ?_⟩
    obtain ⟨b', ruled, checked'⟩ := verdicts y' record few
    exact checked'.unique ((out_check_iff verifies).1 checked) ▸ rules _ _ ruled
  · refine ⟨.nil, 0, fun _ _ _ => ⟨.nil, 0, fun x T _ _ _ _ _ _ _ _ _ _ runs => ?_⟩⟩
    obtain ⟨_, runs⟩ := runs _ isFiltrationOracle_answering
    exact (classical (OracleLaw.classical_of_mean_ne_zero ((runs T le_rfl).trans_ne one_ne_zero))).elim

/-- The program of Corollary 11.15 meets the hypothesis of Corollary 9.11 on every input. -/
public theorem exists_withFiltrationOracle : ∃ A, ∀ (Λ : ModuleLattice) (t : Fin Λ.r → ℚ) (R : ℚ), 0 < R → ∃ T : ℕ,
    SurelyWithFiltrationOracle A (enc (Λ.data, t, R)) T (fun l => l.length ≤ 1 ∧ ∀ X ∈ l, X.n ≤ Λ.n ∧ X.k ≤ Λ.k + 1)
      fun y : BinaryTree => (∃ o, ListsOrDense Λ t √R (2 * √R) o ∧ y = enc o) ∧ bitSize y < T := by
  obtain ⟨s, C, h⟩ := exists_uniqueDecoding
  refine ⟨s.oracle, fun Λ t R hR => ?_⟩
  obtain ⟨b, run⟩ := exists_of_withOracle (h Λ t R hR) le_rfl
    (good' := fun y : BinaryTree => ∃ o, ListsOrDense Λ t √R (2 * √R) o ∧ y = enc o)
    (allowed := fun l => l.length ≤ 1 ∧ ∀ X ∈ l, X.n ≤ Λ.n ∧ X.k ≤ Λ.k + 1)
    (fun o good => ⟨enc o, ⟨o, by cases o <;> exact good.1, rfl⟩, rfl⟩)
    fun _ count _ all _ _ => ⟨count, fun X mem => ⟨(all X mem).1.1.le, X.query_k ▸ (all X mem).1.2.le⟩⟩
  exact ⟨_ ⊔ b, run.imp (Nat.cast_le.2 le_sup_left) fun _ => .imp_right (·.trans_le le_sup_right)⟩

end QL.P01
