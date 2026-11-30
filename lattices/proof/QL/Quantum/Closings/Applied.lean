/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Closings.Passage
public import QL.Quantum.Play.Words
public import QL.Host.Rounds.Sweep
import QL.Machine.Recorded.Alike
import QL.Text.Alg.Records.Queries
import QL.Close.Words.Asked
import Batteries.Data.BitVec.Lemmas
import Crypto.Machine.Paths

/-! # The circuits that are written out are applied to qubits, each gate as a word

First the host that writes templates out, for a guest whose templates are small whatever the oracle answers. -/

public section

namespace QL.Expand

open Crypto Common Machine Tape Density Play
open scoped ENNReal

/-! ## Templates that are small for every oracle -/

section
open Crypto.Lang

variable {x : ℕ} {G : Type} [Gates G] [Gates.Matrices G] [Enc G] [Letters G]

/-- A well-formed template of size at most `N`. -/
@[expose] def Small (V : Common.QuantumCircuit G) (N : ℕ) (S : Template G) : Prop :=
  S.WellFormed V.inputQubits V.outputQubits ∧ S.size ≤ N

/-- One query lists the circuit for a small template. -/
abbrev Listed (V : Common.QuantumCircuit G) (N ρ ω : ℕ) {W W' : ℕ} :
    BitVec W × BitVec W → List (BitVec W' × BitVec W') → Prop := Linked (Small V N) (routine · V) 1 ρ ω

attribute [local irreducible] OracleLaw.prob in
/-- Two events and their complements: if no probability is lost, none is gained. -/
private theorem prob_eq_of_le {W W' m T T' : ℕ} {K₀ : AnswerLaw W} {K : AnswerLaw W'} {P P' ps ps'}
    {input input' : List Word} (halts : HaltsWith (oracleAndCoin W) P ps T input)
    (halts' : HaltsWith (oracleAndCoin W') P' ps' T' input')
    (le : ∀ A : BitVec m → Prop, (K₀.law.prob P ps T input fun r => A r.out) ≤
      K.law.prob P' ps' T' input' fun r => A r.out) (A : BitVec m → Prop) :
    (K₀.law.prob P ps T input fun r => A r.out) = K.law.prob P' ps' T' input' fun r => A r.out := by
  have one := prob_add_not (K := K₀) halts fun (o : BitVec m) _ => A o
  have other := (add_le_add le_rfl (le (¬A ·))).trans
    ((prob_add_not (K := K) halts' fun (o : BitVec m) _ => A o).trans one.symm).le
  rw [ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans one.le))] at other
  exact (le A).antisymm other

attribute [local irreducible] OracleLaw.prob wrapAt Reduction.text Reads.fixed Reads.bound in
/-- If the templates of `P` are small for every oracle, then the host has the law of `P` for all oracles that match,
and it executes what `P` executes without exception. -/
theorem Ample.always {P : PolyOracleProgram} {w} (ample : Ample x G P.widthExponent P.timeExponent w) {κ u N s : ℕ}
    {input : List Word} {V : Common.QuantumCircuit G} (size : V.size ≤ s) (len : input.length = κ)
    (halts : HaltsWith (oracleAndCoin (P.width κ u)) P.prog [κ, u] (P.time κ u) input)
    (small : ∀ K, P.prob u input K (κ := κ) (fun r => QueriesIn (∀ S ∈ ·, Small V N S) r.side.base.log) = 1) :
    let k := κ + u + 1
    let n := Nat.clog 4 (3 * N + 2 * k + 2)
    let g := Nat.clog 4 (s + k + 1)
    let ω := numberWords n g + x
    let T := (N + 1) * (s + 1) * (64 * k + n + 2) ^ w.2.2 * ω
    let told := listingLevel k n g
    let input' := notched input u ++ listing (5 + x) ω V.lines
    let R := (writer x w P).prog
    ∀ W, 64 * ((manyRounds P.widthExponent x).total x).eval told = W → HaltsWith (oracleAndCoin W) R [told] T input' ∧
    (∀ K₀ (K : AnswerLaw W), Matches K₀ K (Listed V N (5 + x) ω) → ∀ A : BitVec (P.width κ u) → Prop,
      P.prob u input K₀ (A ·.out) = K.law.prob R [told] T input' (A ·.out)) ∧
    ∀ {β : Type} {B : Behavior (Sight (oracleAndCoin (P.width κ u))) β} {spells : BitVec (P.width κ u) → β → Prop},
      Executes _ ⊤ [κ, u] input P.prog B spells → Executes (oracleAndCoin W) ⊤ [told] input' R
        (fun l o => ∃ l₀, Grouped (Passed (Listed V N (5 + x) ω)) (l₀.map (·.1)) (l.map (·.1)) ∧ B l₀ o) spells := by
  obtain ⟨_, C, C'⟩ := w
  obtain ⟨c₀, c₁, rfl : _ = _, ample⟩ := ample
  obtain ⟨lt, h, F, fit, given, text, fixed, time, -, each⟩ := ample κ u N s V size
  intro k n g ω T told input' R W total
  have few : V.lines.length ≤ _ := V.length_lines_le.trans given
  have run := exists_run (c := ![c₀, c₁]) (ok := Small V N) (R := (routine · V)) (parts := 1) h
    (reads_least P.widthExponent x C)
    halts (classical_counting (classical_louder halts.1))
    (computes_counting_louder len halts (by unfold Bounded.time; positivity) _) (by simp [len, Nat.add_assoc]; rfl)
    fit few text fixed
    time
  let good (log : List (BitVec (P.width κ u) × BitVec (P.width κ u))) := QueriesIn (∀ S ∈ ·, Small V N S) log
  have served {log} (asked : good log) :
      ∀ e ∈ log, Served (dims P.widthExponent x C k n g lt) V.lines ![c₀, c₁] (Small V N)
      (routine · V) 1 e.1 := by
    obtain ⟨l, hl, all⟩ := asked
    intro e he
    obtain ⟨S, mem, query⟩ := forall₂_mem_left hl he
    have ⟨wf, size⟩ := all S mem
    obtain ⟨expands, room⟩ := each S wf size _ query
    exact ⟨S, query, ⟨wf, size⟩, length_out _ V ▸ lines_routine wf ▸ expands, room⟩
  obtain rfl : W = 64 * (dims P.widthExponent x C k n g lt).total := total.symm.trans (congrArg _ h.total)
  refine ⟨run.1, fun K₀ K matching => prob_eq_of_le halts run.1 fun A => ?_, fun executes => ?_⟩
  · exact (prob_and (B := fun _ z => good z.base.log) halts (small K₀) fun o _ => A o).ge.trans
      ((run.2.2 K₀ (fun o z => A o ∧ good z) fun _ _ h => served h.2).1 K matching _ le_rfl (fun o _ => A o)
        fun o _ _ _ h => o.setWidth_eq.symm ▸ h.1)
  · have any := (run.2.2 (fun _ _ => .uniformOfFintype _) (fun _ => good) fun _ _ => served).2 (small _) ⊤
      (fun _ _ _ _ _ _ _ => PMF.mem_support_uniformOfFintype _) executes
    refine any.mono ?_
    rintro l _ r (⟨o, ⟨⟩, l₀, passed, shown⟩ | ⟨-, never⟩) spelt
    · exact ⟨o, Behavior.to_loose ⟨l₀, passed, shown⟩, spelt _ rfl⟩
    · exact (never fun _ _ => trivial).elim

/-! ## Guests whose templates are small for every oracle -/

variable {α γ : Type} [Enc α] [Enc γ]

variable (G) in
/-- The number of calls in the template for which `q` is the query. -/
noncomputable def callsAt {W : ℕ} (q : BitVec W) : ℕ := sInf (Template.calls '' {S : Template G | IsQuery q S})

omit [Gates.Matrices G] [Letters G] in
private theorem callsAt_le {W : ℕ} (q : BitVec W) (S : Template G) (asked : IsQuery q S) : callsAt G q ≤ S.calls :=
  Nat.sInf_le ⟨S, asked, rfl⟩

omit [Gates.Matrices G] [Letters G] in
private theorem callsAt_eq [Enc.Injective G] {W : ℕ} {q : BitVec W} {S : Template G} (asked : IsQuery q S) :
    callsAt G q = S.calls := by
  obtain ⟨S', asked', same⟩ := Nat.sInf_mem (s := Template.calls '' {S : Template G | IsQuery q S}) ⟨_, S, asked, rfl⟩
  exact same.symm.trans (congrArg _ (IsQuery.unique asked' asked))

/-- Whatever the oracle answers, `P` halts and asks for at most `Q` templates, which are small and contain at most `c`
calls. If the answers are drawn from laws close to those of the circuits, the law of the output is close to `μ`. -/
structure Steady (P : PolyOracleProgram) (u : ℕ) (ξ : α) (V : Common.QuantumCircuit G) (N Q c : ℕ)
    (μ : PMF (Option γ)) :
    Prop where
  halts : P.Halts u ξ
  small : ∀ κ input, Gives κ input ξ → ∀ K,
    P.prob u input K (κ := κ) (fun r => QueriesIn (∀ S ∈ ·, Small V N S) r.side.base.log) = 1
  few : ∃ B : ∀ W, Behavior (Sight (oracleAndCoin W)) (Option γ), P.Behaves u ξ (fun _ => ⊤) B ∧ ∀ W l o,
    B W l (some o) → (logOf (l.map (·.1))).length ≤ Q ∧ ((logOf (l.map (·.1))).map (callsAt G ·.1)).sum ≤ c
  near : ∀ (ν : Template G → PMF (List Bool)) (ε : ℝ), 0 ≤ ε →
    (∀ S, Small V N S → (ν S).totalVariation ((routine S V).law (.basis 0)) ≤ ε) →
      P.Outputs u ξ (Draws ν) fun μ' : PMF (Option γ) => μ'.totalVariation μ ≤ Q * ε

/-- A program that carries out a text with small jobs is steady: its templates are small and few, and the law of its
output moves by at most the sum of the errors of the answers. -/
theorem steady_of_carries [HMode] [Phase] [Spelling G] [Hosts G] {E : HEnv} [Spelling.Sound G E] [Gates.Lawful G]
    {P : PolyOracleProgram} {ξ : α} {t : Alg holeSig (Option γ)} {V : Common.QuantumCircuit G} {u N Q c : ℕ} {μ}
    (h : Carries P u ξ (fun T => T.qubits * 2 + 1) (t.subst (Hole.trusted · G))) (hV : V.WellFormed)
    (wf : t.Asks holeAns (HJob.WF V.inputQubits V.outputQubits)) (size : 3 * t.total holeAns HJob.cost ≤ N)
    (few : t.events (.on holeAns) ≤ Q) (calls : t.total holeAns HJob.calls ≤ c)
    (law : t.Dist (holeLaws (V.box hV V.blank E)) μ) : Steady P u ξ V N Q c μ := by
  have small {ans} : (t.subst (Hole.trusted · G)).Asks ans (Sum.elim ⊤ (Small V N)) := by
    refine .subst_asked (fun J _ => sure_trusted J) fun J asked =>
      .bind (.ask ⟨(wf J asked).template, ?_⟩) fun _ _ => .pure
    have cost : ((3 * J.cost : ℕ) : ℝ≥0∞) ≤ N := by grw [Nat.cast_mul, asked.le_total, ← size]; rfl
    exact HJob.size_template_le.trans (Nat.cast_le.1 cost)
  have count {ans} : (t.subst (Hole.trusted · G)).wp
      ((Laws.on ans).fn (Sum.elim (fun _ => 0) fun _ => ((1 : ℕ) : ℝ≥0∞))) 0 0 ≤ Q :=
    (spends_trusted fun _ => 1).trans ((Alg.count_le_events fun _ => le_rfl).trans few)
  refine ⟨h.halts, fun κ input given K => ?_, ⟨_, h.executes, fun W l o run => ?_⟩, fun ν ε hε near => ?_⟩
  · refine prob_eq_one_of_imp (h.executes.jointly h.halts (E := fun _ l => ∀ S ∈ l, Small V N S)
      (fun qs o shown S hS => ?_) given K) fun _ ⟨_, _, asked⟩ => asked
    obtain ⟨q, mem, right⟩ := List.mem_filterMap.1 (List.mem_reverse.1 hS)
    obtain rfl := Sum.getRight?_eq_some_iff.1 right
    exact shown.forall_mem (good := Sum.elim ⊤ (Small V N)) Display.answers_queries
      (fun q asked _ _ call => call.1 ▸ List.forall_mem_singleton.2 (small q asked))
      (fun _ _ _ noted => (show _ = [] from noted) ▸ nofun) _ mem
  · exact ⟨(mul_one _).ge.trans (length_logOf_le count run), sum_logOf_le callsAt_le
      ((spends_trusted _).trans (by simpa only [HJob.calls_template] using calls)) run⟩
  let drawn : OracleClass (Template G) fun _ => List Bool := fun S => {(ν S).map some}
  have : drawn.Total := ⟨fun S => ⟨_, rfl⟩⟩
  have close : (t.subst (Hole.trusted · G)).NearLaws (askLaws (fun T => T.qubits * 2 + 1) drawn)
      (askLaws (fun T => T.qubits * 2 + 1) (V.spec G)) (Sum.elim 0 fun _ => ε) := by
    rintro (n | S) asked _ mem
    · exact ⟨_, mem, (PMF.tv_self _).le⟩
    obtain ⟨_, rfl, rfl⟩ := mem
    refine ⟨_, ⟨_, by
      rw [← Common.QuantumCircuit.specWithState_blank]
      exact law_routine_mem hV V.blank.state S, rfl⟩, ?_⟩
    exact (PMF.tv_map_le ..).trans ((PMF.tv_map_le ..).trans (state_blank V ▸ near S (small _ asked)))
  refine fun κ input given K draws =>
    (h.law (L := drawn) fun μ' below => ?_).output κ input given K (draws.obeys fun _ => rfl)
  refine PMF.tv_le_of_pr _ _ fun A => below.pr_le (add_nonneg (PMF.pr_nonneg ..) (by positivity)) ?_
  have exact := ((refines_trusted (G' := G) rfl (answers_box hV)).wp_subst wf _).trans_eq (law.prob (· ∈ A))
  refine (close.prob_le_mul (p := Sum.elim (fun _ => 0) fun _ => ((1 : ℕ) : ℝ≥0∞)) (e := ε) (Q := Q)
    (by rintro (_ | _) <;> simp)
    ((Alg.wp_mono_laws (L' := .on ⊤) (fun _ _ _ _ _ => trivial) le_rfl le_rfl).trans count)).trans ?_
  rw [ENNReal.ofReal_add (PMF.pr_nonneg ..) (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  exact add_le_add_left exact _

end

/-! ## The circuits are applied -/

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G] {δ : ℝ}

/-- The first `n` bits of an answer. -/
abbrev outcomes {V : ℕ} (n : ℕ) (x : BitVec V) : List Bool := List.ofFn fun i : Fin n => x.getLsbD i

/-- The query lists a circuit without measurements on at most `nq` qubits, of which at most `U` are read. -/
structure Playable {V a : ℕ} (ρ ω nq U : ℕ) (q : BitVec V) (R : Routine a G) : Prop where
  listed : IsListing ρ ω [q] R
  pure : ∀ i, .measure i ∉ R.circuit
  fits : a * R.copyCount + R.zeroQubits ≤ nq
  few : R.out.length ≤ U

/-- The gates and the measurements for a query that lists a circuit are the words of its steps and its last qubits. -/
@[expose] def Spells (W : WordTable G δ) (ρ ω U : ℕ) {V nq : ℕ} (gates : BitVec V → List (Placed nq))
    (reads : BitVec V → List (Fin nq)) : Prop := ∀ q a (R : Routine a G) (h : Playable ρ ω nq U q R),
  gates q = (R.circuit.map (Step.along (Fin.castLEEmb h.fits))).flatMap W.gates ∧
    reads q = R.out.map (Fin.castLE h.fits)

/-- The program `H` of the quantum machine runs `A` and answers each query by a circuit on new qubits. -/
structure Plays (U m : ℕ) {V nq : ℕ} (gates : BitVec V → List (Placed nq)) (reads : BitVec V → List (Fin nq))
    (H : Prog Empty Empty) (A : Prog (Adjoin (Adjoin Empty)) Empty) (Λ : ℕ) (input : List Word) (T T' : ℕ) : Prop where
  qubits : QubitsOn H [Λ] input (max nq 64 : ℕ)
  halts : HaltsOn H [Λ] input T'
  law : ∀ good : BitVec m → Prop,
    .ofReal (outputWeight H [Λ] T' input good) = (kernel U gates reads).law.prob A [Λ] T input (good ·.out)
  executes : ∀ {β : Type} {B : Behavior (Sight (oracleAndCoin V)) β} {spells : BitVec m → β → Prop},
    Executes _ ⊤ [Λ] input A B spells → Executes .empty ⊤ [Λ] input H
      (fun l o => ∃ l₀, Grouped (Performed U gates reads) (l₀.map (·.1)) (l.map (·.1)) ∧ B l₀ o) spells

private theorem outcomes_answerOf {V U n : ℕ} {y : List Bool} (len : y.length = n) (few : n ≤ U) (room : n ≤ V) :
    outcomes n (answerOf V U y) = y :=
  List.ext_getElem (by simp [len]) fun i _ hi => by
    simp [answerOf, Common.word, BitVec.getElem_ofFnLE, show i < V by omega, show i < U by omega, hi]

omit [Enc G] in
/-- The acts of the words are those of a run. -/
private theorem runs_acts {W : WordTable G δ} {a n : ℕ} {R : Routine a G} (pure : ∀ i, .measure i ∉ R.circuit)
    (fits : a * R.copyCount + R.zeroQubits ≤ n) {y : List Bool} (len : y.length = R.out.length) : W.Runs R y
      (acts ((R.circuit.map (Step.along (Fin.castLEEmb fits))).flatMap W.gates) (R.out.map (Fin.castLE fits)) y) := by
  refine ⟨n, R.circuit.map fun s => (W.gates (s.along (Fin.castLEEmb fits))).map fun g =>
    .gate g.gate fun j => g.qubit j, fits, List.forall₂_map_right_iff.2 (List.forall₂_same.2 ?_), len, ?_⟩
  · rintro (g | g | i) hs
    iterate 2 exact List.map_map
    exact (pure _ hs).elim
  · simp [Play.acts, List.flatMap_def, List.zipWith_map_left, Function.comp_def]

private theorem acts_hadamards (x : Word) : acts (hadamards 64) (List.finRange 64)
    (List.ofFn fun i : Fin 64 => x.getLsbD i) = WordTable.tossing x := by
  simp only [Play.acts, hadamards, WordTable.tossing, ← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map,
    List.zipWith_map_right, List.zipWith_self, Function.comp_def]

/-- A template that is written out has no measurement. -/
private theorem pure_of_copies {Z : Glue G} {T : Template G} {D : Common.QuantumCircuit G} {R : Routine D.otherQubits G}
    (h : Copies T D (Z.lines D.inputQubits D.outputQubits D.otherQubits) R) : ∀ i, .measure i ∉ R.circuit := by
  intro i hs
  have flip {s v}
      (hv : v ∈ (Z.lines D.inputQubits D.outputQubits D.otherQubits (t := T.qubits) (r := T.registerCount) s).1 ++
        (Z.lines D.inputQubits D.outputQubits D.otherQubits s).2) :
      v ≠ [3, 0, i.1] := by
    obtain ⟨_, -, _, _, -, _, rfl⟩ := Z.flips _ _ _ _ _ s v hv
    simp
  obtain ⟨s, -, line⟩ := List.mem_flatMap.1 (h.steps ▸ List.mem_map_of_mem (f := stepLine) hs)
  cases s with
  | gate => simp [stepLine, gateLine] at line
  | call inv =>
    dsimp only at line
    rw [List.append_assoc, List.mem_append, List.mem_append, or_left_comm, ← List.mem_append] at line
    refine line.elim (fun copied => ?_) (flip · rfl)
    obtain ⟨_, -, same⟩ := List.mem_map.1 copied
    cases inv <;> simp [stepLine, gateLine] at same
  | _ => exact flip line rfl

section
variable {W m T : ℕ} {P : Prog (Adjoin (Adjoin Empty)) Empty} {ps : List ℕ} {input : List Word} {β β' : Type}
  {B : Behavior (Sight (oracleAndCoin W)) β} {B' : Behavior (Sight (oracleAndCoin W)) β'} {spells : BitVec m → β → Prop}
  {spells' : BitVec m → β' → Prop}

/-- What all executions of one text have in common holds for those of another text of the same program. -/
private theorem executes_and (halts : HaltsWith (oracleAndCoin W) P ps T input) (h : Executes _ ⊤ ps input P B spells)
    (h' : Executes _ ⊤ ps input P B' spells') {E : List (Event (oracleAndCoin W)) → Prop}
    (all : ∀ l o, B' l (some o) → E (l.map (·.1))) : Executes _ ⊤ ps input P
      (fun l o => ∃ l₀, (l₀.map (·.1) = l.map (·.1) ∧ E (l₀.map (·.1))) ∧ B l₀ o) spells := by
  have total := (all_tree_louder (Φ := ⊤) ((Tape.haltsWith_iff.1 halts).2.mono fun _ _ _ => trivial)).total
  exact silence_louder P ▸ h.of_paths (Q := louder P) (N := T) (N' := T) (link := fun l l' => l = l' ∧ E l) halts.1
    (t := (louder P).output _ ps 0 T input m)
    (fun T' le => by rw [Prog.output, Prog.output, Prog.tree_eq_of_total total le]) fun p r path => by
      obtain ⟨l, o, events, shown, -⟩ := h'.of_path halts.1 path fun _ _ => trivial
      exact ⟨p, r, path, fun _ _ => trivial, ⟨rfl, events ▸ all l o shown⟩, fun _ => id⟩

end

omit [Gates.Matrices G] in
private theorem registers_le (T : Template G) : T.registerCount ≤ (bitsOf T).length := by
  have : T.registerCount < leafCount (unary T.registerCount) := by
    simp
  have : leafCount (unary T.registerCount) ≤ leafCount T :=
    le_add_left (le_add_right le_rfl)
  have := leafCount_le_length_bitsOf T
  omega

variable [Letters G] {V : Common.QuantumCircuit G} {N ρ ω nq U : ℕ}

private theorem length_small {S : Template G} (h : Small V N S) :
    (routine S V).circuit.length ≤ 10 * (N + 1) * (V.size + 1) :=
  (le_of_add_le_right (le_of_add_le_left (size_routine_le h.1))).trans (by gcongr; exact h.2)

variable [Gates.Lawful G] {W : WordTable G δ} (hV : V.WellFormed)
  (room : ∀ {W₀} (q : BitVec W₀) S, IsQuery q S → Small V N S → W₀ ≤ U →
    V.otherQubits * S.registerCount + (frame S V).further ≤ nq) {W₀ W₁ : ℕ} (wide : W₀ ≤ U) {gates :
      BitVec W₁ → List (Placed nq)} {reads : BitVec W₁ → List (Fin nq)}
include hV room wide

/-- The one query for a small template lists a circuit that can be played. -/
private theorem playable {e : BitVec W₀ × BitVec W₀} {es : List (BitVec W₁ × BitVec W₁)} (h : Listed V N ρ ω e es) :
    ∃ S last, es = [last] ∧ IsQuery e.1 S ∧ Small V N S ∧ Playable ρ ω nq U last.1 (routine S V) ∧
      e.2 = Common.word W₀ (bitsOf (outcomes (routine S V).out.length last.2)) := by
  obtain ⟨S, last, sent, rfl, asked, small, listed, one, answer⟩ := h
  obtain rfl : sent = [] := List.eq_nil_of_length_eq_zero (by simpa using one)
  exact ⟨S, last, rfl, asked, small, ⟨listed, pure_of_copies (Z := glue G) (copies_routine hV small.1),
    room _ S asked small wide, (length_out S V).trans_le (S.wires_le.trans (asked.1.trans wide))⟩, answer⟩

/-- The guest gets answers with the laws of the circuits of words. -/
private theorem matches_words [Enc.Injective G] {K₀ : AnswerLaw W₀} {ν : Template G → PMF (List Bool)}
    (draws : Draws ν K₀) (hν : ∀ S fits, ν S = W.law (n := nq) (routine S V) fits)
    (spells : Spells W ρ ω U gates reads) :
    Matches K₀ (kernel U gates reads) (Listed V N ρ ω) := by
  intro q Q reply sent linked t t' _ _ _
  obtain ⟨S, _, ⟨⟩, asked, -, plays, -⟩ := playable hV room wide (linked 0)
  obtain rfl : reply = fun b => Common.word W₀ (bitsOf (outcomes (routine S V).out.length b)) := funext fun b => by
    obtain ⟨S', _, ⟨⟩, asked', -, -, answer⟩ := playable hV room wide (linked b)
    rwa [asked'.unique asked] at answer
  obtain ⟨applied, measured⟩ := spells _ _ _ plays
  rw [draws _ _ _ asked, hν S plays.fits, kernel, applied, measured, WordTable.law]
  simp only [born, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun y => congrArg (fun l => Common.word W₀ (bitsOf l))
    (outcomes_answerOf (by simp) plays.few (length_out_le plays.listed)))

/-- The events of the guest are carried out; a query costs the gates of a small template, and a copy for each call. -/
private theorem carried [Enc.Injective G] {l₀ : List (Event (oracleAndCoin W₀))}
    {l₁ : List (Event (oracleAndCoin W₁))} {l₂} (spells : Spells W ρ ω U gates reads)
    (passed : Grouped (Passed (Listed V N ρ ω)) l₀ l₁) (performed : Grouped (Performed U gates reads) l₁ l₂) :
    ∃ parts, List.Forall₂ (W.CarriedOut (glue G) V) l₀ parts ∧ l₂ = parts.flatMap (·.events) ∧
      (parts.map (·.gates)).sum ≤ (logOf l₀).length * (10 * (N + 1) * (V.size + 1)) ∧
      (parts.map (·.copies)).sum = ((logOf l₀).map (callsAt G ·.1)).sum := by
  replace passed := passed.forall₂ fun s u one => one.single fun _ _ h =>
    have ⟨_, last, same, _⟩ := playable hV room wide h
    ⟨last, same⟩
  obtain ⟨parts, each, rfl⟩ := performed
  induction passed generalizing parts with
  | nil => exact ⟨[], .nil, List.forall₂_nil_left_iff.1 each ▸ rfl, Nat.zero_le _, rfl⟩
  | @cons s s' l₀ _ one _ ih =>
    obtain ⟨u, parts, done, others, rfl⟩ := List.forall₂_cons_left_iff.1 each
    obtain ⟨rest, carried, events, count, copies⟩ := ih parts others
    suffices ∃ c k, W.CarriedOut (glue G) V s ⟨c, k, u⟩ ∧
        c + (logOf l₀).length * (10 * (N + 1) * (V.size + 1)) ≤
          (logOf (s :: l₀)).length * (10 * (N + 1) * (V.size + 1)) ∧
        k + ((logOf l₀).map (callsAt G ·.1)).sum = ((logOf (s :: l₀)).map (callsAt G ·.1)).sum from
      have ⟨c, k, first, le, same⟩ := this
      ⟨⟨c, k, u⟩ :: rest, .cons first carried, congrArg (u ++ ·) events, (Nat.add_le_add_left count c).trans le,
        (congrArg (k + ·) copies).trans same⟩
    unfold Passed at one
    split at one
    · obtain rfl := (List.cons.inj one).1
      exact ⟨0, 0, congrArg _ done, by simp [logOf, exchanges, Transcript.base, Transcript.log]⟩
    · obtain rfl := (List.cons.inj one).1
      exact ⟨0, 0, congrArg _ (acts_hadamards _ ▸ done), by simp [logOf, exchanges, Transcript.base, Transcript.log]⟩
    · obtain ⟨_, linked, same⟩ := one
      obtain ⟨S, last, rfl, asked, small, plays, answer⟩ := playable hV room wide linked
      obtain rfl := (List.cons.inj same).1
      obtain ⟨y, len, outcome, rfl⟩ := done
      obtain ⟨applied, measured⟩ := spells _ _ _ plays
      rw [measured, List.length_map] at len
      rw [outcome, outcomes_answerOf len plays.few (length_out_le plays.listed)] at answer
      refine ⟨_, _, ⟨S, _, y, _, asked, copies_routine hV small.1, runs_acts plays.pure plays.fits len, answer,
        by rw [applied, measured]⟩, ?_⟩
      simpa [logOf, exchanges, Transcript.base, Transcript.log, Nat.add_mul, Nat.add_comm, callsAt_eq asked] using
        length_small small
    · exact one.elim

omit room wide in
attribute [local irreducible] OracleLaw.prob in
/-- The program `H`, which plays the circuits that the host around `P` writes, carries out what `P` executes; the law
of its output is close to that of `P`. -/
theorem Ample.applied [Enc.Injective G] {α γ : Type} [Enc α] [Enc γ] {P : PolyOracleProgram} {x : ℕ} {w}
    (ample : Ample x G P.widthExponent P.timeExponent w) {ξ : α} {u Q c s κ T' : ℕ} {μ : PMF (Option γ)}
    (steady : Steady P u ξ V N Q c μ) (size : V.size ≤ s) {input : List Word} (given : Gives κ input ξ) {ε : ℝ}
    (h₀ : 0 ≤ δ) (small : (Q * (10 * (N + 1) * (V.size + 1)) : ℕ) * δ ≤ ε)
    (qubits : (V.size + 1) * (P.width κ u + 1) ≤ nq) {H : Prog Empty Empty} :
    let k := κ + u + 1
    let n := Nat.clog 4 (3 * N + 2 * k + 2)
    let g := Nat.clog 4 (s + k + 1)
    let ω := numberWords n g + x
    let told := listingLevel k n g
    let input' := notched input u ++ listing (5 + x) ω V.lines
    ∀ {W₁} {gates : BitVec W₁ → List (Placed nq)} {reads},
      64 * ((manyRounds P.widthExponent x).total x).eval told = W₁ →
    Spells W (5 + x) ω (P.width κ u) gates reads → Plays (P.width κ u) (P.width κ u) gates reads H (writer x w P).prog
      told input' ((N + 1) * (s + 1) * (64 * k + n + 2) ^ w.2.2 * ω) T' →
    Within H [told] input' T' (max nq 64 : ℕ) (fun p => ∃ μ' : PMF (Option γ), μ'.totalVariation μ ≤ ε ∧
      ∀ y, p (fun r : BitVec (P.width κ u) => Says r y) = (μ' (some y)).toReal) ∧
    ∀ B : Behavior (Sight (oracleAndCoin (P.width κ u))) (Option γ),
      Executes _ ⊤ [κ, u] input P.prog B (m := P.width κ u) (orFailure Says) → Executes .empty ⊤ [told] input' H
        (W.carrying (glue G) V c ε B) (m := P.width κ u) (orFailure Says) := by
  intro k n g ω told input' W₁ gates reads total spells plays
  have halts := steady.halts κ input given
  obtain ⟨-, law, executes⟩ := ample.always size given.1 halts (steady.small κ input given) _ total
  have room {W₀} (q : BitVec W₀) S (asked : IsQuery q S) (_ : Small V N S) (le : W₀ ≤ P.width κ u) :
      V.otherQubits * S.registerCount + (frame S V).further ≤ nq := by
    have wires := S.wires_le.trans (asked.1.trans le)
    have lengths : V.inputQubits + V.outputQubits + V.otherQubits ≤ V.size := Nat.le_add_right ..
    have product : V.otherQubits * S.registerCount ≤ V.size * P.width κ u :=
      Nat.mul_le_mul (by omega) ((registers_le S).trans (asked.1.trans le))
    change _ + (V.inputQubits + V.outputQubits + S.qubits + (V.otherQubits + 1)) ≤ _
    nlinarith
  refine ⟨⟨plays.qubits, T', le_rfl, plays.halts, ?_⟩, fun B run => ?_⟩
  · classical
    let ν (S : Template G) := if h : V.otherQubits * (routine S V).copyCount + (routine S V).zeroQubits ≤ nq then
      W.law (routine S V) h
      else (routine S V).law (.basis 0)
    obtain ⟨K₀, draws⟩ := exists_draws ν (P.width κ u)
    obtain ⟨μ', near, out⟩ := steady.near ν ((10 * (N + 1) * (V.size + 1) : ℕ) * δ) (by positivity) (fun S hS => by
      unfold ν
      split
      · exact (W.tv_law_le h₀ (pure_of_copies (Z := glue G) (copies_routine hV hS.1)) _).trans
          (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (length_small hS)) h₀)
      · exact (PMF.tv_self _).le.trans (by positivity)) κ input given K₀ draws
    refine ⟨μ', near.trans (le_of_eq_of_le (by push_cast; ring) small), fun y => ?_⟩
    rw [← out y, law K₀ _ (matches_words hV room le_rfl draws (fun _ fits => dite_eq_left fits) spells) (Says · y),
      ← plays.law (Says · y), ENNReal.toReal_ofReal (outputWeight_nonneg _)]
  · obtain ⟨B₀, shown, few⟩ := steady.few
    refine (plays.executes (executes (executes_and halts run (shown κ input given)
      (E := fun l => (logOf l).length ≤ Q ∧ ((logOf l).map (callsAt G ·.1)).sum ≤ c) (few _)))).mono ?_
    rintro l o r ⟨l₁, performed, l₂, passed, l₀, ⟨same, count, calls⟩, run⟩ spelt
    obtain ⟨parts, each, events, total, copies⟩ := carried hV room le_rfl spells (same ▸ passed) performed
    refine ⟨o, Behavior.to_loose ⟨l₀, parts, List.forall₂_map_left_iff.1 each, events, le_trans ?_ small,
      copies.trans_le calls, run⟩, spelt⟩
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (total.trans (Nat.mul_le_mul_right _ count))) h₀

end QL.Expand
