/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Expand.Host
import QL.Quantum.Expand.Segments
public import QL.Quantum.Expand.Routine
import QL.Quantum.Listing.Copies.Template
import QL.Num.Bits.Basic
public import QLStatement.Base.Tie.Given.Listed
public import QL.Quantum.Texts.Close.Mixture
public import QL.Quantum.Ops.Calls.FillPoly
import QL.Num.Logs.Basic
import Crypto.Lang.Program.ReductionSound

/-! # What the host asks and returns; circuits for coherent calls, and one circuit around a given one -/

public section

namespace QL.Expand

open Crypto Crypto.Lang Crypto.Comp Crypto.Quantum Common Machine Tape
open scoped ENNReal

variable {e x C : ℕ} {G : Type} [Gates G] [Gates.Matrices G] [Enc G]

/-! ## The run -/

section
variable {E : Level} {Λ : ℕ} {D : Dims} (h : Reads E x C Λ D) {l : List (List ℕ)} {input : List Word}
  {c : Fin 2 → BinaryTree}

/-- The state of the host between two calls: the programs stay. -/
private def Keeps (codes : Fin 2 → Fin D.M → Word) (top : Fin D.M → Word) (A B : Fin D.M → Fin D.M → Word)
    (s : State.Val D) : Prop :=
  ∃ gin gout qa ans count sent more, s = { gin, gout, qa, ans, count, sent, more, codes, top, A, B }

/-- A state of the host whose programs are the given ones satisfies `Keeps`. -/
private theorem Keeps.intro {codes : Fin 2 → Fin D.M → Word} {top : Fin D.M → Word} {A B : Fin D.M → Fin D.M → Word}
    {gin gout qa ans count sent more} :
    Keeps codes top A B { gin, gout, qa, ans, count, sent, more, codes, top, A, B } := ⟨_, _, _, _, _, _, _, rfl⟩

/-- What holds of every state whose programs are the given ones holds of every state that satisfies `Keeps`. -/
private theorem Keeps.elim {codes : Fin 2 → Fin D.M → Word} {top : Fin D.M → Word} {A B : Fin D.M → Fin D.M → Word}
    {motive : State.Val D → Prop} (each : ∀ gin gout qa ans count sent more,
      motive { gin, gout, qa, ans, count, sent, more, codes, top, A, B }) (s) (kept : Keeps codes top A B s) :
    motive s := by
  obtain ⟨gin, gout, qa, ans, count, sent, more, rfl⟩ := kept
  apply each

/-- The programs are loaded, the guest gets its input, and the host returns what the guest returns. -/
private theorem exists_start (len : input.length = D.κ) (fit : Fit (5 + D.x) D.ω l) (given : l.length ≤ D.G)
    (text : textSize (c 0 ⫶ c 1 ⫶ .nil) ≤ D.J) : let X := wrapAt h (c 0 ⫶ c 1 ⫶ .nil)
    let μ := memOf (input ++ listing (5 + D.x) D.ω l)
    ∃ codes top A B r s, Held D.J codes top A B c ∧ Keeps codes top A B s ∧ Input.Val.given r = rows _ _ l ∧
      ((X.start μ).All fun _ y => List.ofFn (X.host.input.get y) = input) ∧
      ∀ t, X.den t μ = (simulate ((serve D (smallAt D)).handler r) 0 (t input) s).map (·.1) := by
  obtain ⟨codes, top, A, B, held, lib⟩ := den_libOf (Θ := D.sig) (J := D.J) (loads_load (c 0 ⫶ c 1 ⫶ .nil))
    (show _ ≤ 256 * D.J by have := D.facts; omega)
    (c := c) (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
  let words (i : Fin D.κ) : Word := input.getD i 0
  have same : List.ofFn words = input := List.ext_getElem (by simp [len]) fun i _ hi => by simp [words, hi]
  have listed : (input ++ listing (5 + D.x) D.ω l).drop D.κ = listing _ _ l := List.drop_left' len
  have beyond : (input ++ listing (5 + D.x) D.ω l).drop (D.κ + D.G * ((5 + D.x) * D.ω)) = [] :=
    List.drop_eq_nil_of_le (by simpa [len, length_listing fit] using Nat.mul_le_mul_right _ given)
  intro X μ
  have read : X.read μ = ({ inp := words, given := rows _ _ l } : Input.Val D) := by
    simp only [X, μ, Reduction.read, toldVal, wrapAt, wrapOf, Reads.laid, Layout.readR, Homes.read, Home.read,
      Home.cells, memFrom_memOf, Lang.Shape.size, Nat.mul_one, List.drop_zero, listed, read_listing fit]
    congr 15
    funext i
    simp [words, memOf, List.getElem?_append_left, len]
  let start (gin codes top A B) : State.Val D := {
    gin, gout := fun _ => 0, qa := fun _ => 0, ans := fun _ => 0, count := fun _ => 0, sent := fun _ => 0
    more := fun _ => 0, codes, top, A, B }
  have empty : X.layout.readW μ = start (fun _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ _ => 0) fun _ _ => 0 := by
    simp [X, μ, wrapAt, wrapOf, Reads.laid, Layout.readW, beyond]
    rfl
  have pre : X.start μ = .done (start words codes top A B) := by
    rw [Reduction.start, read, empty]
    run_proc [X, start, wrapAt, wrapOf, preP, lib]
  refine ⟨codes, top, A, B, _, start words codes top A B, held, ⟨_, _, _, _, _, _, _, rfl⟩, congrArg _ read,
    pre ▸ .done same, fun t => ?_⟩
  rw [X.den_eq_denOn, Reduction.denOn, X.denAround_of_start pre, ← same]
  exact (congrArg _ (ITree.bind_done _)).trans (ITree.map_map ..)

variable {codes : Fin 2 → Fin D.M → Word} {top : Fin D.M → Word} {A B : Fin D.M → Fin D.M → Word}

private theorem eq_of_support {α : Type} {μ ν : PMF α} (h : ∀ a, ν a ≠ 0 → μ a = ν a) : μ = ν :=
  PMF.eq_of_le fun a => by by_cases zero : ν a = 0; exacts [zero ▸ zero_le, (h a zero).ge]

/-- The oracle draws the answer to `y` from the law `ν y`. -/
@[expose] def Draws {I : Type} [Enc I] {W : ℕ} (ν : I → PMF (List Bool)) (K : AnswerLaw W) : Prop :=
  ∀ t q y, IsQuery q y → K t q = (ν y).map fun l => Common.word W (bitsOf l)

section
variable {I : Type} [Enc I] {ν : I → PMF (List Bool)} {W : ℕ} {K : AnswerLaw W}

theorem exists_draws [Enc.Injective I] (ν : I → PMF (List Bool)) (W : ℕ) : ∃ K : AnswerLaw W, Draws ν K := by
  classical
  refine ⟨fun _ q => if h : ∃ y : I, IsQuery q y then (ν h.choose).map fun l => Common.word W (bitsOf l) else .pure 0,
    fun t q y hq => ?_⟩
  beta_reduce
  rw [dite_eq_left ⟨y, hq⟩, (Exists.choose_spec (⟨y, hq⟩ : ∃ y : I, IsQuery q y)).unique hq]

theorem Draws.obeys (h : Draws ν K) {L : OracleClass I fun _ => List Bool} (hν : ∀ y, (ν y).map some ∈ L y) :
    Obeys K L := fun t q y hq => ⟨_, hν y, fun l hl => by
  rw [h t q y hq, PMF.toOuterMeasure_map_apply, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact congrArg _ (Set.ext fun l => (holds_word_iff hl).trans (eq_comm.trans Option.some_inj.symm))⟩

end

omit [Enc G] in
private theorem prob_congr {a : ℕ} {R : Density.Routine a G} {σ : Crypto.QState a} {A B : List Bool → Prop}
    (h : ∀ y, y.length = R.out.length → (A y ↔ B y)) : R.prob σ A = R.prob σ B := by
  classical exact Finset.sum_congr rfl fun _ _ => if_congr (h _ List.length_ofFn) rfl rfl

/-- An oracle that runs circuits gives possible answers only. -/
theorem _root_.QL.Common.RunsListed.possible {a W ρ ω : ℕ} {σ : Crypto.QState a} {K : AnswerLaw W}
    (hK : RunsListed G ρ ω σ K) {t q r} (hr : K t q r ≠ 0) (before : Possible G ρ ω σ t) :
    Possible G ρ ω σ (⟨some none, q, r⟩ :: t) := by
  intro q' r' l suffix R listed
  obtain same | earlier := List.suffix_cons_iff.1 suffix
  · obtain ⟨⟨⟩, rfl⟩ := List.cons.inj same
    let y := (bitList r).take R.out.length
    have length : y.length = R.out.length := by simpa [y] using length_out_le listed
    rw [prob_congr (B := (· = y)) fun z hz => by rw [List.prefix_iff_eq_take, hz], ← ENNReal.ofReal_pos,
      ← hK t q R listed y length, pos_iff_ne_zero, ne_eq, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
    exact ⟨r, hr, List.take_prefix ..⟩
  · exact before _ _ _ earlier R listed

section
variable {I : Type} [Enc I] {a : ℕ} (ok : I → Prop) (R : I → Density.Routine a G) (parts : I → ℕ)

variable (D l c) in
/-- The query asks for a circuit `R y`, which the host can write in `parts y` parts. -/
@[expose] def Served (q : BitVec (64 * D.V)) : Prop := ∃ y, IsQuery q y ∧ ok y ∧
  Expands D c y l (R y).lines (R y).out.length (parts y) ∧ a * (R y).copyCount + (R y).zeroQubits ≤ D.total * parts y

/-- The queries of the host, at most `parts y`, list the circuit that the guest asks for, and the guest gets the
outcomes. -/
@[expose] def Linked {W W' : ℕ} (ρ ω : ℕ) (e : BitVec W × BitVec W) (es : List (BitVec W' × BitVec W')) : Prop :=
  ∃ y last sent, es = last :: sent ∧ IsQuery e.1 y ∧ ok y ∧ IsListing ρ ω (es.map (·.1)) (R y) ∧ es.length ≤ parts y ∧
    e.2 = Common.word W (bitsOf (List.ofFn fun i : Fin (R y).out.length => last.2.getLsbD i))

variable {ok R parts}

omit [Gates.Matrices G] in
/-- The handler passes records and coins on, and it answers a query by having its circuit run. -/
private theorem hands (held : Held D.J codes top A B c) {r : Input.Val D} (given : r.given = rows _ _ l) :
    Hands ((serve D (smallAt D)).handler r) (Keeps codes top A B) (Served D l c ok R parts)
      (Linked ok R parts (5 + D.x) D.ω) := by
  obtain ⟨inp, rfl⟩ : ∃ inp, r = { inp, given := rows _ _ l } := ⟨r.inp, given ▸ rfl⟩
  refine ⟨fun q => Keeps.elim fun gin gout qa ans count sent more => ?_, fun _ s kept => ⟨_, fun _ => kept, rfl⟩, ?_⟩
  · exact ⟨_, fun _ => .intro, (serve D (smallAt D)).call_forward (hb := rfl) rfl rfl ..⟩
  rintro q s ⟨y, hq, good, expands, room⟩
  revert s
  refine Keeps.elim fun gin gout qa ans count sent more => ?_
  have received : Lang.slice 0 D.V (by omega) (splice 0 qa (wordsOfBits (words (64 * D.V)) q)) = wordsOfBits D.V q :=
    funext fun i => by
      simp [Lang.slice, splice, show i.1 < words (64 * D.V) from i.2.trans_eq (words_mul _).symm]; rfl
  refine sends_answerP held expands hq (fun _ _ => not_continued D.facts.2.1) (fun e es len last marked lists => ?_)
    received (fun _ _ _ _ => .intro) ..
  refine ⟨y, e, es, rfl, hq, good, ⟨last, List.forall_mem_map.2 marked, ?_, ?_, ?_⟩, len.le, rfl⟩
  · rwa [← List.map_reverse, List.flatMap_map]
  · rwa [show words (64 * D.total) = _ from words_mul _, List.length_map, len]
  · exact expands.outcomes.trans (Nat.mul_le_mul_left _ D.facts.2.2.2.2.2.1)

variable {W W' ρ ω : ℕ} {σ : Crypto.QState a} {K₀ : AnswerLaw W}

omit [Gates.Matrices G] in
private theorem begins {qs : List (BitVec W')} {R : Density.Routine a G} (listed : IsListing ρ ω qs R) (b : BitVec W')
    {z : List Bool} (hz : z.length = R.out.length) :
    (z <+: bitList b) ↔ z = List.ofFn fun i : Fin R.out.length => b.getLsbD i := by
  rw [List.prefix_iff_eq_take, hz]
  exact Eq.congr_right (List.ext_getElem (by simpa using length_out_le listed) fun i _ hi => by
    simp [-BitVec.getLsbD_eq_getElem])

omit [Gates.Matrices G] in
/-- The parts that wait are those of the listing at hand. -/
private theorem Linked.waiting {q : BitVec W'} {sent rest : List (BitVec W' × BitVec W')} {R' : Density.Routine a G}
    (listed : IsListing ρ ω (q :: sent.map (·.1)) R') {x : List (BitVec W × BitVec W)}
    (before : Grouped (Linked ok R parts ρ ω) x rest) :
    IsListing ρ ω (q :: Common.waiting (sent ++ rest)) R' := by
  refine waiting_append listed ?_ ▸ listed
  obtain ⟨_, _ | ⟨⟨_, _, _, rfl, -, -, earlier, -⟩, -⟩, rfl⟩ := before
  · nofun
  · rintro _ ⟨⟩
    exact earlier.1

variable (G ρ ω σ) in
/-- The latest answer is possible. -/
private def PossibleNow (z : List (BitVec W' × BitVec W')) : Prop := ∀ q r l, z = (q, r) :: l →
  ∀ R : Density.Routine a G, IsListing ρ ω (q :: Common.waiting l) R → 0 < R.prob σ (· <+: bitList r)

variable [Gates.Lawful G] (draws : Draws (fun y => (R y).law σ) K₀) (hσ : Density.IsState σ)
include draws hσ

/-- With an oracle that runs circuits, the guest gets answers with the law of the outcomes. -/
theorem Draws.law (same : ∀ {q : BitVec W} {y y'}, IsQuery q y → IsQuery q y' → R y = R y') {K : AnswerLaw W'}
    (hK : RunsListed G ρ ω σ K) : Matches K₀ K (Linked ok R parts ρ ω) := by
  intro q Q reply sent linked t t' rest log before
  obtain ⟨y, _, _, ⟨⟩, hq, -, listed, -⟩ := linked 0
  replace listed := log ▸ Linked.waiting listed before
  let outcomes (b : BitVec W') := List.ofFn fun i : Fin (R y).out.length => b.getLsbD i
  obtain rfl : reply = fun b => Common.word W (bitsOf (outcomes b)) := funext fun b => by
    obtain ⟨y', _, _, ⟨⟩, hq', -, -, -, answer⟩ := linked b
    rwa [same hq' hq] at answer
  rw [draws _ _ _ hq]
  beta_reduce
  rw [show (R y).law σ = (K t' Q).map outcomes from eq_of_support ?_, PMF.map_comp]; rfl
  intro z hz
  obtain ⟨b, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hz
  rw [(R y).law_apply hσ, ← hK t' Q _ listed _ List.length_ofFn,
    ← PMF.toOuterMeasure_apply_singleton (PMF.map ..), PMF.toOuterMeasure_map_apply]
  exact congrArg _ (Set.ext fun b => (begins listed b List.length_ofFn).trans eq_comm)

/-- From a possible answer the guest gets an answer of positive probability. -/
private theorem Draws.possible (e) (es : List (BitVec W' × BitVec W')) (t rest) (linked : Linked ok R parts ρ ω e es)
    (before : Grouped (Linked ok R parts ρ ω) (Transcript.base t).log rest)
    (possible : PossibleNow G ρ ω σ (es ++ rest)) : K₀ t e.1 e.2 ≠ 0 := by
  obtain ⟨y, e', _, rfl, hq, -, listed, -, answer⟩ := linked
  have drawn := possible _ _ _ rfl _ (Linked.waiting listed before)
  rw [prob_congr fun z hz => begins listed e'.2 hz, ← ENNReal.ofReal_pos, ← (R y).law_apply hσ] at drawn
  rw [draws _ _ _ hq, answer]
  exact (PMF.mem_support_map_iff ..).2 ⟨_, drawn.ne', rfl⟩

end

omit [Gates.Matrices G] in
include h in
attribute [local irreducible] Reduction.text Reduction.time Reduction.den Reads.fixed Dims.time in
/-- The host around the guest `P'`, which is `P` with its records, halts in time, and a run that sends `q` parts takes
the time for `q` parts. Each event among good queries of `P` has at least its probability, and if the queries are almost
surely good, the host executes what `P` executes, unless the exchanges up to some time are not `fine`. -/
theorem exists_run {Λ₀ D₀} (h₀ : Reads E x C Λ₀ D₀) {I : Type} [Enc I] {a : ℕ} {ok : I → Prop}
    {R : I → Density.Routine a G} {parts : I → ℕ} {P P' ps T₀ T F S Q} {input₀ : List Word}
    (halts : HaltsWith (oracleAndCoin (64 * D.V)) P ps T₀ input₀) (plain : Prog.Classical P')
    (guest : P'.Computes (Rec (oracleAndCoin (64 * D.V))) [D.κ] 0 (fun _ => (louder P).outputWords _ ps 0 T₀ D.V input₀)
      (askingTime S Q) (· = input)) (len : input.length = D.κ) (fit : Fit (5 + D.x) D.ω l) (given : l.length ≤ D.G)
    (text : textSize (c 0 ⫶ c 1 ⫶ .nil) ≤ D.J) (fixed : h.fixed (c 0 ⫶ c 1 ⫶ .nil) ≤ F)
    (fast : D.time F S (Q * (2 ^ D.K + 1)) ≤ T) :
    let H := silence ((wrapAt h₀ (c 0 ⫶ c 1 ⫶ .nil)).text.plug P')
    let input' := input ++ listing (5 + D.x) D.ω l
    let link : _ → List (BitVec (64 * D.total) × BitVec (64 * D.total)) → Prop := Linked ok R parts (5 + D.x) D.ω
    HaltsWith (oracleAndCoin (64 * D.total)) H [Λ] T input' ∧ Timed (64 * D.total) H [Λ] input' (D.time F S) ∧
    ∀ (K₀ : AnswerLaw (64 * D.V))
      (A : BitVec (64 * D.V) → List (BitVec (64 * D.V) × BitVec (64 * D.V)) → Prop),
      (∀ o y, A o y → ∀ e ∈ y, Served D l c ok R parts e.1) →
      let p := K₀.law.prob P ps T₀ input₀ fun r => A r.out r.side.base.log
      (∀ K : AnswerLaw (64 * D.total), Matches K₀ K link → ∀ m ≤ 64 * D.V, ∀ B : BitVec m → List _ → Prop,
        (∀ o y z, Grouped link y z → A o y → B (o.setWidth m) z) →
        p ≤ K.law.prob H [Λ] T input' fun r => B r.out r.side.base.log) ∧
      (p = 1 → ∀ fine : List _ → Prop,
        (∀ e es t rest, link e es → Grouped link (Transcript.base t).log rest → fine (es ++ rest) → K₀ t e.1 e.2 ≠ 0) →
        ∀ {β : Type} {B : Behavior (Sight (oracleAndCoin (64 * D.V))) β} {spells : BitVec (64 * D.V) → β → Prop},
        Executes _ ⊤ ps input₀ P B spells → Executes (oracleAndCoin (64 * D.total)) ⊤ [Λ] input' H
          (Behavior.unless (fun l o => ∃ l₀, Grouped (Passed link) (l₀.map (·.1)) (l.map (·.1)) ∧ B l₀ o)
            fun t => ¬∀ z, z <:+ (Transcript.base t.reverse).log → fine z) fun r o => ∀ b ∈ o, spells r b) := by
  classical
  obtain ⟨each, covers, times⟩ := time_wrapAt h text fixed
  have time := (le_of_add_le_left (times S Q 0)).trans fast
  rw [← text_wrapAt h h₀]
  intro H input' link
  obtain ⟨codes, top, A, B, r, s, held, keeps, lines, start, run⟩ := exists_start h len fit given text
  have prices {W} : (recording (oracleAndCoin W)).prices = 1 :=
    funext fun o => by rcases o with (_ | _ | _ | _ | _) | _ | _ <;> rfl
  have hosting : Prog.Computes _ (recording _).qsig [Λ] 0 _ _ (· = input') Eff.charge :=
    (wrapAt h _).computes guest (by rintro _ rfl; exact start)
  have ends T' (le : T ≤ T') := hosting.at (T' := T') (by simpa [prices] using time.trans le)
  have hosted := haltsWith_of_within ((wrapAt h _).classical_text _ rfl rfl plain) (ends T le_rfl).1 rfl
  have silent : HaltsWith (oracleAndCoin (64 * D.total)) H [Λ] T input' :=
    ⟨classical_silence.2 hosted.1, stops_silence hosted.2⟩
  have counted : Timed (64 * D.total) H [Λ] input' (D.time F S) := by
    refine (Prog.atHalt_iff fun _ _ => id).2 ?_
    rintro _ rfl fuel es last path
    obtain ⟨last', muted, -, steps, -⟩ := (rel_tree_silence fuel).path path
    obtain ⟨es', path', paid, asked⟩ := path_of_mute_queries each muted
    have spent := (wrapAt h _).cost_le (root := recording (oracleAndCoin (64 * D.total))) guest
      (by rw [prices]; exact covers) (φ₀ := 0) (start.mono fun _ _ given => ⟨given, le_rfl⟩) path'
    have same p : askingTime S Q (p - forQuery (p (.inl (some (some none))))) = askingTime S 0 p := by
      simp [askingTime, forQuery]
    have time := times S 0 (Trace.counts es (.inl (some none)))
    rw [prices, same, asked] at spent
    rw [prices] at paid
    rw [Nat.zero_mul, Nat.zero_add] at time
    refine le_trans ?_ time
    simp only [H, Prog.pathOutcome, length_silence, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Reduction.time] at spent ⊢
    omega
  have words {m} (hm : m ≤ 64 * D.V) : words m ≤ D.V := (words_mono hm).trans_eq (words_mul _)
  have tree := guest.classical rfl plain
  have loud := ((louder P).map_outputWords (Θ := Rec (oracleAndCoin (64 * D.V))) (ps := ps) (w := 0) (fuel := T₀)
    (words le_rfl) input₀).symm
  have output {m} (hm : m ≤ 64 * D.V) T' (le : T ≤ T') :=
    ((ends T' le).2 _ rfl m (words hm)).trans (congrArg _ (run _))
  generalize (louder P).outputWords _ ps 0 T₀ D.V input₀ = t at tree loud output
  have pass := hands (ok := ok) (R := R) (parts := parts) held lines
  refine ⟨silent, counted, fun K₀ E good => ?_⟩
  intro p
  let paid (b : Fin D.V → Word) (y : Transcript (oracleAndCoin _)) : ℝ≥0∞ :=
    if E (bitsOfWords _ b) y.base.log then 1 else 0
  have served b y (ne : paid b y ≠ 0) := good _ _ (by_contra fun no => ne (ite_eq_right no))
  have worth_guest : p ≤ worth K₀.law (mute t) paid [] (Ket.zero 0) := by
    refine (mean_le_output fun o (y : Transcript (oracleAndCoin _)) => if E o y.base.log then 1 else 0).trans_eq ?_
    rw [← silence_louder P, output_silence, loud, mute_map, worth_map]
  refine ⟨fun K law m hm E' linked => worth_guest.trans (.trans ?_ (mean_output silent.1 silent.timely
    fun o (y : Transcript (oracleAndCoin _)) => if E' o y.base.log then 1 else 0).ge),
    fun sure fine possible _ _ _ executes => ?_⟩
  · rw [output_silence, output hm T le_rfl, mute_map, mute_map, worth_map, worth_map]
    refine pass.worth_le law tree (f := fun b y => if E' (bitsOfWords _ b) y.base.log then 1 else 0) served
      (fun o y z hz => ?_) (x := []) (y := []) keeps .nil
    unfold paid
    split
    · exact (ite_eq_left (setWidth_bitsOfWords o (.inl hm) ▸ linked _ _ _ hz ‹_›)).ge
    · exact zero_le
  · have := withheld_wrapAt h (c 0 ⫶ c 1 ⫶ .nil) P'
    refine executes.unless_of_paths (N := T₀) halts.1 (output le_rfl) fun p' _ spelt isFine => ?_
    obtain ⟨_, words, rfl⟩ := ITree.path_map.1 spelt
    obtain ⟨b, hosting, rfl⟩ := ITree.path_map.1 words
    obtain ⟨p, path, passed⟩ := pass.exists_path possible tree served (fun _ _ => ite_le_one le_rfl zero_le_one) keeps
      .nil (sure.ge.trans worth_guest) hosting fun z hz => not_not.1 isFine z (List.append_nil _ ▸ hz :)
    exact ⟨p, _, loud ▸ ITree.path_map.2 ⟨_, path, rfl⟩, fun _ _ => trivial, passed, fun _ => id⟩

end

/-! ## From the run of the guest to that of the host -/

section
variable {I α : Type} {O : I → Type} [Enc I] [∀ y, Enc (O y)] [Enc α] {P : PolyOracleProgram} {u : ℕ} {ξ : α}
  {L : OracleClass I O} {E E' : List I → Prop}

private theorem asks_and [Enc.Injective I] (halts : P.Halts u ξ) (h : P.Asks u ξ L E) (h' : P.Asks u ξ L E') :
    P.Asks u ξ L fun l => E l ∧ E' l :=
  fun κ input hx K hK => prob_eq_one_of_imp (prob_inf (halts κ input hx) (h κ input hx K hK) (h' κ input hx K hK))
    fun _ ⟨⟨l, hl, e⟩, _, hl', e'⟩ => ⟨l, hl, e, List.right_unique_forall₂'
      (R := fun (e : BitVec _ × _) y => IsQuery e.1 y) (fun _ _ _ => IsQuery.unique) hl' hl ▸ e'⟩

/-- The time of the guest with its records. -/
private theorem time_louder_le (κ : ℕ) : 2 * P.time κ 0 + (κ + 2) ≤ (64 * κ + 2) ^ (P.timeExponent + 2) :=
  have one : 1 ≤ P.time κ 0 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  calc _ ≤ P.time κ 0 * (64 * κ + 2) ^ 2 := by
        nlinarith [Nat.zero_le (P.time κ 0 * κ), Nat.zero_le (P.time κ 0 * κ ^ 2)]
    _ = _ := (pow_add ..).symm

end

attribute [local irreducible] OracleLaw.prob in
/-- A program has the run of another one if events among the good queries do not lose probability; of a good output
the first `m'` bits say all. -/
theorem hasRun_of_le {γ : Type} [Enc γ] {W W' m m' T T' a ρ ω : ℕ} {σ : Crypto.QState a} {K₀ : AnswerLaw W}
    {P P' ps ps'} {input input' : List Word} (halts : HaltsWith (oracleAndCoin W) P ps T input)
    (halts' : HaltsWith (oracleAndCoin W') P' ps' T' input') (oracle : ∃ K : AnswerLaw W', RunsListed G ρ ω σ K)
    {good : BitVec m → List (BitVec W × BitVec W) → Prop}
    {link : List (BitVec W × BitVec W) → List (BitVec W' × BitVec W') → Prop}
    {E : List (Density.Routine a G) → ℕ → Prop} {F : ℕ → ℕ}
    (timed : ∀ O, ∀ r ∈ runsWith (ar := oracleAndCoin W') P' ps' T' input' O 0,
      r.cost ≤ F (r.calls (.inl (some none))))
    (sure : (K₀.law.prob P ps T input fun r => good r.out r.side.base.log) = 1)
    (le : ∀ K : AnswerLaw W', RunsListed G ρ ω σ K → ∀ (A : BitVec m → List _ → Prop) (B : BitVec m' → List _ → Prop),
      (∀ o y, A o y → good o y) → (∀ o y z, link y z → A o y → B (o.setWidth m') z) →
      (K₀.law.prob P ps T input fun r => A r.out r.side.base.log) ≤
        K.law.prob P' ps' T' input' fun r => B r.out r.side.base.log)
    (written : ∀ o y z, link y z → good o y → ∀ c ≤ F z.length, ∃ parts l, z = parts.flatten ∧
      List.Forall₂ (fun es R => IsListing ρ ω (es.map (·.1)) R) parts l ∧ E l c)
    (short : ∀ o y, good o y → ∀ v : γ, Says (o.setWidth m') v ↔ Says o v) {Φ : PMF (Option γ) → Prop} {μ} (hμ : Φ μ)
    (law : ∀ y, (K₀.law.prob (m := m) P ps T input (Says ·.out y)) = μ (some y)) :
    HasRun ρ ω σ P' ps' input' W' m' T' E Φ := by
  let lists (z : List (BitVec W' × BitVec W')) c := ∃ (parts : List _) (l : List _), z = parts.flatten ∧
    List.Forall₂ (fun es R => IsListing ρ ω (es.map (·.1)) R) parts l ∧ E l c
  refine ⟨halts', oracle, fun K hK => prob_cost timed (A := lists) (le_antisymm prob_le_one (sure.ge.trans
    (le K hK good (fun _ z => ∀ c ≤ F z.length, lists z c) (fun _ _ => id) written))),
    fun K hK => ⟨μ, hμ, fun y => ?_⟩⟩
  have part {A : BitVec m → Prop} {B : BitVec m' → Prop} (imp : ∀ o z, good o z → A o → B (o.setWidth m')) :=
    (prob_and (B := fun o z => good o z.base.log) halts sure fun o _ => A o).ge.trans
      (le K hK (fun o z => A o ∧ good o z) (fun o _ => B o) (fun _ _ => And.right) fun o z _ _ h => imp o z h.2 h.1)
  have one := prob_add_not (K := K₀) halts fun (o : BitVec m) _ => Says o y
  have le := (add_le_add le_rfl (part (B := (¬Says · y)) fun o z h => mt (short o z h y).1)).trans
    ((prob_add_not (K := K) halts' fun (o : BitVec m') _ => Says o y).trans one.symm).le
  rw [ENNReal.add_le_add_iff_right (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans one.le))] at le
  exact (le.antisymm (part (B := (Says · y)) fun o z h => (short o z h y).2)).trans (law y)

/-! ## One circuit around the given one -/

private theorem Dims.le_total (D : Dims) {w : ℕ} (hw : w ≤ 64 * D.U) : D.N * (w + D.G) ≤ D.total :=
  have ⟨_, words, _⟩ := D.pos
  Nat.mul_le_mul_left _ (Nat.add_le_add (le_trans (by unfold Dims.L Dims.n; omega)
    (Nat.le_mul_of_pos_right _ (by positivity))) (Nat.le_mul_of_pos_right _ (by positivity)))

/-- The number of words of a part. -/
@[expose] def Level.total (L : Level) (x : ℕ) : LenExpr :=
  let record := LenExpr.mul (.const (5 + x)) L.number
  let row := LenExpr.add (.add (.mul (.const 64) L.seen) L.spare)
    (.mul (.add L.words (.const 1)) (.mul (.const 64) record))
  .mul (.mul L.rounds (.add (.add (.mul (.const 3) row) (.const 1)) (.mul (.const 3) L.given))) record

theorem Reads.total {L : Level} {Λ : ℕ} {D : Dims} (h : Reads L x C Λ D) : (L.total x).eval Λ = D.total := by
  have extra : x = D.x := h.extra
  simp only [Level.total, LenExpr.eval, h.words, h.seen, h.spare, h.number, h.given, h.rounds, extra, Dims.total,
    Dims.L, Dims.n]
  ring

/-! ## From coherent calls to circuits -/

/-- The host around `P` for records of `5 + x` numbers, which passes on what `P` sends to the recorder; the guest counts
the number that it is to be told. The data `w`: the two programs of the tree machine, the exponent of their time, the
exponent of the time of the host. -/
@[expose] def writer (x : ℕ) (w : BinaryTree × ℕ × ℕ) (P : PolyOracleProgram) : PolyOracleProgram :=
  ⟨silence ((host P.widthExponent x w.2.1 w.1).plug (counting (louder P.prog))), P.widthExponent, w.2.2⟩

private theorem exists_host_writer (x a b : ℕ) (w : BinaryTree × ℕ × ℕ) :
    ∃ (H : HostProgram _ Empty _ Empty) (l : List _),
    ∀ A, writer x w ⟨A, a, b⟩ = ⟨H.plug ((louder A).behind l), a, w.2.2⟩ := by
  obtain ⟨H, hosts⟩ : ∃ H : HostProgram _ Empty _ Empty, ∀ A, silence ((host a x w.2.1 w.1).plug A) = H.plug A :=
    ⟨_, fun A => (plug_silentHost (host a x w.2.1 w.1) trivial A (own := withheld_wrapAt _ _ A)).symm⟩
  simp only [writer, hosts, counting]
  exact ⟨H, _, fun _ => rfl⟩

omit [Gates.Matrices G] in
theorem fit_given (narrow : Narrow G x) {ω : ℕ} {V : Common.QuantumCircuit G} (wide : x < ω)
    (small : V.inputQubits + V.outputQubits + V.otherQubits + 6 ≤ 2 ^ (64 * ω)) : Fit (5 + x) ω V.lines :=
  fun v hv => by
  have step := fit_stepLine narrow wide small
  simp only [Common.QuantumCircuit.lines, List.mem_cons, List.mem_map] at hv
  rcases hv with rfl | ⟨g | i, -, rfl⟩
  · simp; omega
  · exact step (.gate g)
  · exact step (.measure i)

/-- The sizes suffice for templates of size at most `N`. -/
private theorem suits [Letters G] (narrow : Narrow G x) {κ n g N : ℕ} {T : Template G} {V : Common.QuantumCircuit G}
    (hn : 3 * N + 2 ≤ 4 ^ n) (hg : V.size + 1 ≤ 4 ^ g) (lt : κ < 4 ^ g)
    (wf : T.WellFormed V.inputQubits V.outputQubits) (size : T.size ≤ N) {q : BitVec (64 * (κ + 1) ^ e)}
    (hq : IsQuery q T) :
    Suits (dims e x C κ n g lt) T V ∧ V.otherQubits * T.registerCount + (frame T V).further ≤
      (dims e x C κ n g lt).total := by
  simp only [Template.size, Common.QuantumCircuit.size] at size hg
  have registers : V.otherQubits * T.registerCount ≤ 4 ^ n * 4 ^ g :=
    mul_comm V.otherQubits _ ▸ Nat.mul_le_mul (by omega) (by omega)
  have rounds : 4 ^ n ≤ 4 ^ n * 4 ^ g := Nat.le_mul_of_pos_right _ (by omega)
  have given : 4 ^ g ≤ 4 ^ n * 4 ^ g := Nat.le_mul_of_pos_left _ (by omega)
  have further : (frame T V).further = V.inputQubits + V.outputQubits + T.qubits + (V.otherQubits + 1) := rfl
  refine ⟨⟨wf, hq.1, show V.size + 1 ≤ 2 * 4 ^ g by unfold Common.QuantumCircuit.size; omega,
    lines_routine wf ▸ fit_lines narrow (Nat.lt_add_of_pos_left (Nat.succ_pos _)) (routine T V)
      (le_trans (by rw [k_routine, b_routine]; omega) (wide_many x n g)),
    fit_given narrow (Nat.lt_add_of_pos_left (Nat.succ_pos _)) (le_trans (by omega) (wide_many x n g))⟩, ?_⟩
  · have : 0 < numberWords n g := Nat.succ_pos _
    calc _ ≤ 4 ^ n * (2 * 4 ^ g * (3 * (5 * 1))) := by rw [mul_assoc 2, mul_left_comm, ← mul_assoc (4 ^ n)]; omega
      _ ≤ 4 ^ n * (_ + 2 * 4 ^ g * (3 * ((5 + x) * ((numberWords n g + x) * 1)))) := by
        refine Nat.mul_le_mul_left _ (le_add_left ?_)
        gcongr <;> omega

/-- The queries are well-formed templates, and their list is in `E`. -/
private def Good {W : ℕ} (V : Common.QuantumCircuit G) (E : List (Template G) → Prop)
    (log : List (BitVec W × BitVec W)) :
    Prop := QueriesIn (fun l : List (Template G) => (∀ S ∈ l, S.WellFormed V.inputQubits V.outputQubits) ∧ E l) log

section
variable {W Q N : ℕ} {V : Common.QuantumCircuit G} {σ : V.State} {E E' : List (Template G) → Prop}

private theorem prob_good [Enc.Injective G] {α γ : Type} [Enc α] [Enc γ] {P : PolyOracleProgram} {u : ℕ} {x : α}
    {ok : Template G → Prop} {Φ : PMF (Option γ) → Prop} (hP : P.CoherentWithState u x V σ ok Q N Φ)
    (asks : P.Asks u x (V.specWithState σ G) E) {κ input} (hx : Gives κ input x) {K : AnswerLaw (P.width κ u)}
    (hK : Obeys K (V.specWithState σ G)) :
    P.prob u input K (fun r => Good V (fun l => E l ∧ (l.map Template.size).sum ≤ N ∧
      (l.map Template.calls).sum ≤ Q ∧ l.length ≤ P.time κ u) r.side.base.log) = 1 := by
  have halts := hP.runs.halts
  have all := asks_and halts hP.runs.calls (asks_and halts asks (asks_and halts hP.size hP.calls))
  refine prob_eq_one_of_imp (prob_inf (halts κ input hx) (all κ input hx K hK) (B := (·.length ≤ P.time κ u))
    (prob_length (halts κ input hx))) ?_
  rintro r ⟨⟨l, hl, ⟨-, wf⟩, asked, size, calls⟩, len⟩
  exact ⟨l, hl, fun S hS => (wf S hS).1, asked, size, calls, hl.length_eq ▸ len⟩

private theorem Good.served [Letters G] {D : Dims} {log : List (BitVec (64 * D.V) × _)} (h : Good V E log)
    {c : Fin 2 → BinaryTree} {parts}
    (each : ∀ l, E l → ∀ S ∈ l, S.WellFormed V.inputQubits V.outputQubits → ∀ q : BitVec (64 * D.V), IsQuery q S →
      Expands D c S V.lines (lines S V) S.qubits (parts S) ∧ V.otherQubits * S.registerCount + (frame S V).further ≤
        D.total * parts S) :
    ∀ q ∈ log, Served D V.lines c (·.WellFormed V.inputQubits V.outputQubits) (routine · V) parts q.1 := by
  obtain ⟨l, hl, wf, asked⟩ := h
  intro q hq
  obtain ⟨S, mem, query⟩ := forall₂_mem_left hl hq
  obtain ⟨expands, room⟩ := each l asked S mem (wf S mem) _ query
  refine ⟨S, query, wf S mem, ?_, by rwa [k_routine, b_routine]⟩
  exact length_out _ V ▸ lines_routine (wf _ mem) ▸ expands

private theorem Good.written [Letters G] [Enc.Injective G] [Gates.Lawful G] {W' ρ ω : ℕ} {parts : Template G → ℕ}
    {log : List (BitVec W × _)} {log' : List (BitVec W' × BitVec W')} (hV : V.WellFormed) (h : Good V E log)
    (linked : Grouped (Linked (·.WellFormed V.inputQubits V.outputQubits) (routine · V) parts ρ ω) log log') :
    ∃ (l : List (Template G)) (sent : List _), (∀ S ∈ l, S.WellFormed V.inputQubits V.outputQubits) ∧ E l ∧
      log' = sent.flatten ∧ List.Forall₂ (fun es R => IsListing ρ ω (es.map (·.1)) R) sent (l.map (routine · V)) ∧
      List.Forall₂ (fun S R => Copies S V (around V.inputQubits V.outputQubits V.otherQubits) R)
      l (l.map (routine · V)) ∧ log'.length ≤ (l.map parts).sum := by
  obtain ⟨l, hl, wf, asked⟩ := h
  obtain ⟨sent, linked, rfl⟩ := linked
  suffices each : List.Forall₂ (fun es R => IsListing ρ ω (es.map (·.1)) R) sent (l.map (routine · V)) ∧
      sent.flatten.length ≤ (l.map parts).sum from ⟨l, sent, wf, asked, rfl, each.1,
    List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun S hS => copies_routine hV (wf S hS)), each.2⟩
  clear wf asked
  induction linked generalizing l with
  | nil => cases hl; exact ⟨.nil, le_rfl⟩
  | cons one _ ih =>
    obtain ⟨S, _, _, -, hS, -, listed, few, -⟩ := one
    cases hl with
    | cons hS' rest =>
      obtain rfl := hS.unique hS'
      exact ⟨.cons listed (ih _ rest).1, List.length_append.trans_le (Nat.add_le_add few (ih _ rest).2)⟩

private theorem Passed.relayed [Letters G] [Gates.Lawful G] (hV : V.WellFormed) {W' ρ ω : ℕ} {parts}
    {s : QL.Event (oracleAndCoin W)} {l : List (QL.Event (oracleAndCoin W'))}
    (h : Passed (Linked (·.WellFormed V.inputQubits V.outputQubits) (routine · V) parts ρ ω) s l) :
    Relayed ρ ω (glue G) V s l := by
  unfold Passed at h
  split at h
  iterate 2 exact h
  · obtain ⟨_, ⟨S, last, sent, rfl, asked, wf, listed, -, answer⟩, events⟩ := h
    exact ⟨S, _, last, sent, asked, copies_routine hV wf, listed, length_out S V ▸ answer, events⟩
  · exact h.elim

attribute [local irreducible] OracleLaw.prob wrapAt Reduction.text Reads.fixed Reads.bound in
/-- The host around `P'`, which is `P` with its records, writes the templates out if the rounds do; so does a program
`A` that mirrors it. -/
private theorem relays [Letters G] [Enc.Injective G] [Gates.Lawful G] {L : Level} {Λ Λ₀ D D₀} (h : Reads L x C Λ D)
    (h₀ : Reads L x C Λ₀ D₀)
    {α γ : Type} [Enc α] [Enc γ] [Enc.Injective γ] {P : PolyOracleProgram} {u : ℕ} {ξ : α} {ok : Template G → Prop}
    {Φ : PMF (Option γ) → Prop} (hV : V.WellFormed) (hP : P.CoherentWithState u ξ V σ ok Q N Φ)
    (asks : P.Asks u ξ (V.specWithState σ G) E') {κ input} (hx : Gives κ input ξ)
    (wide : D.V = (κ + u + 2) ^ P.widthExponent) {P' input' S m} (plain : Prog.Classical P')
    (guest : P'.Computes (Rec (oracleAndCoin (P.width κ u))) [D.κ] 0 (fun _ => (louder P.prog).outputWords _ [κ, u] 0
      (P.time κ u) ((κ + u + 2) ^ P.widthExponent) input) (askingTime S m) (· = input')) (len : input'.length = D.κ)
    (fit : Fit (5 + D.x) D.ω V.lines) (given : V.size + 1 ≤ D.G) {c₀ c₁ : BinaryTree}
    (text : textSize (c₀ ⫶ c₁ ⫶ .nil) ≤ D.J) {B B' T T' C' F W A told found} {slow : ℕ → ℕ} {parts : Template G → ℕ}
    (fixed : h.fixed (c₀ ⫶ c₁ ⫶ .nil) ≤ F) (fast : D.time F S (m * (2 ^ D.K + 1)) ≤ T) (total : W = D.total)
    (each : ∀ l, E' l → (l.map Template.size).sum ≤ N → ∀ S ∈ l, S.WellFormed V.inputQubits V.outputQubits →
      ∀ q : BitVec (64 * D.V), IsQuery q S → Expands D ![c₀, c₁] S V.lines (lines S V) S.qubits (parts S) ∧
        V.otherQubits * S.registerCount + (frame S V).further ≤ D.total * parts S)
    (size : ∀ l, (∀ S ∈ l, S.WellFormed V.inputQubits V.outputQubits) → E' l → (l.map Template.size).sum ≤ N →
      l.length ≤ P.time κ u → (l.map fun S => (routine S V).size).sum ≤ B l ∧ E l ∧
        ∀ q ≤ (l.map parts).sum, min T' (slow (D.time F S q)) ≤ B' l) :
    let H := silence ((wrapAt h₀ (c₀ ⫶ c₁ ⫶ .nil)).text.plug P')
    let words := input' ++ listing (5 + D.x) D.ω V.lines
    (HaltsWith (oracleAndCoin (64 * W)) H [Λ] T words → Mirrors (64 * W) (P.width κ u) A told found T' H [Λ] words
      T slow) →
    PolyOracleProgram.Relays (5 + D.x) D.ω ⟨A, P.widthExponent, C'⟩ P (glue G) V σ.1 κ u told (64 * W) input
      found B B' T'
      E Φ := by
  subst total
  intro H words mirror
  obtain ⟨_, W, _⟩ := D
  obtain rfl : W = _ := wide
  have hν := law_routine_mem hV σ
  obtain ⟨K₀, draws⟩ := exists_draws (fun S => (routine S V).law σ.1) (P.width κ u)
  have halts := hP.runs.halts κ input hx
  have sure := prob_good hP asks hx (draws.obeys hν)
  obtain ⟨μ, hμ, law⟩ := hP.runs.output κ input hx K₀ (draws.obeys hν)
  have few : V.lines.length ≤ _ := V.length_lines_le.trans given
  have run := exists_run (c := ![c₀, c₁]) (ok := (·.WellFormed V.inputQubits V.outputQubits)) (R := (routine · V))
    (parts := parts) h
    h₀ halts plain
    guest len fit few text fixed fast
  have served {y} (hy : Good V _ y) := hy.served fun l (hl : E' l ∧ _ ∧ (l.map Template.calls).sum ≤ Q ∧
    l.length ≤ P.time κ u) => each l hl.1 hl.2.1
  replace mirror := mirror run.1
  refine ⟨hasRun_of_le (G := G) (K₀ := K₀) (good := fun _ => Good V _) halts mirror.halts
    (exists_runsListed σ.2 ..) (F := fun q => min T' (slow (Dims.time _ F S q)))
    (fun O r hr => have ⟨halted, time⟩ := mirror.halts.2 O r hr
      le_min time (mirror.timed run.2.1 T' O _ _ rfl r hr halted)) sure
    (fun K hK A B good linked =>
      ((run.2.2 K₀ A fun o y hy => served (good o y hy)).1 K (draws.law σ.2 (fun h h' => h.unique h' ▸ rfl) hK) _
        le_rfl B linked).trans_eq (mirror.law K fun o t => B o t.base.log).symm)
    (fun _ _ _ linked hy c spent => ?_)
    (fun o _ _ (v : γ) => iff_of_eq (congrArg (Says · v) o.setWidth_eq :)) hμ law, fun B executes => ?_⟩
  · obtain ⟨l, sent, wf, hl, log, listed, copies, count⟩ := hy.written hV linked
    obtain ⟨gates, asked, steps⟩ := size l wf hl.1 hl.2.1 hl.2.2.2
    exact ⟨sent, _, log, listed, l, copies, List.map_map ▸ gates, spent.trans (steps _ count), asked⟩
  refine (mirror.events ((run.2.2 K₀ (fun _ => Good V _) fun _ _ => served).2 sure _ (draws.possible σ.2)
    executes)).mono ?_
  rintro l _ r ⟨l₁, same, ⟨a, ⟨⟩, l₀, ⟨sent, passed, events⟩, shown⟩ | ⟨⟨⟩, stray⟩⟩ spelt
  · exact ⟨_, Behavior.to_loose (.inl ⟨a, rfl, l₀, sent,
      (List.forall₂_map_left_iff.1 passed).imp fun _ _ => Passed.relayed hV, same ▸ events, shown⟩), spelt⟩
  · refine ⟨_, Behavior.to_loose (.inr ⟨rfl, fun possible => stray ?_⟩), spelt⟩
    rintro _ hz q r l rfl
    exact possible q r l (same ▸ hz)

end

variable (G x) in
/-- At the level of `PolyOracleProgram.Written`, the host with the data `w` has the sizes and the time for every guest
with the exponents `a`, `b`, for all templates of size at most `N` and circuits of size at most `s`. -/
@[expose] def Ample [Letters G] (a b : ℕ) (w : BinaryTree × ℕ × ℕ) : Prop := ∃ c₀ c₁, w.1 = c₀ ⫶ c₁ ⫶ .nil ∧
  ∀ (κ u N s : ℕ) (V : Common.QuantumCircuit G), V.size ≤ s →
    let k := κ + u + 1
    let n := Nat.clog 4 (3 * N + 2 * k + 2)
    let g := Nat.clog 4 (s + k + 1)
    let T := (N + 1) * (s + 1) * (64 * k + n + 2) ^ w.2.2
    let S := (64 * κ + u + 2) ^ b * (8 * k + 11)
    ∃ lt, let D := dims a x w.2.1 k n g lt
    ∃ (h : Reads (manyRounds a x) x w.2.1 (listingLevel k n g) D) (F : ℕ), Fit (5 + x) D.ω V.lines ∧
      V.size + 1 ≤ D.G ∧ textSize w.1 ≤ D.J ∧ h.fixed w.1 ≤ F ∧ D.time F S (S * 2) ≤ T * D.ω ∧
      10 * (N + (64 * κ + u + 2) ^ b) * (V.size + 1) ≤ T ∧ ∀ R : Template G, R.WellFormed V.inputQubits V.outputQubits →
        R.size ≤ N → ∀ q : BitVec (64 * D.V), IsQuery q R → Expands D ![c₀, c₁] R V.lines (lines R V) R.qubits 1 ∧
          V.otherQubits * R.registerCount + (frame R V).further ≤ D.total * 1

attribute [local irreducible] wrapAt Reduction.text Reads.fixed Reads.bound in
theorem exists_ample [Letters G] [Letters.Fast G] (narrow : Narrow G x) (a b : ℕ) :
    ∃ᵈ w : BinaryTree × ℕ × ℕ, Ample x G a b w := by
  obtain ⟨c₀, c₁, C₀, writes⟩ := exists_writes_turn G x
  let c := c₀ ⫶ c₁ ⫶ .nil
  let C := C₀ + (textSize c).size
  obtain ⟨d, hd⟩ := exists_timeMany_le a x C ((reads_least (min a 1) x 0).bound (manyRounds a x) C c) (b + 1)
  refine ⟨(c, C, d + (b + 1)), c₀, c₁, rfl, fun κ u N s V hs => ?_⟩
  intro k n g T S
  have hn : 3 * N + 2 * k + 2 ≤ 4 ^ n := Nat.le_pow_clog (by decide) _
  have hg : s + k + 1 ≤ 4 ^ g := Nat.le_pow_clog (by decide) _
  have pos : 0 < (64 * κ + u + 2) ^ b := by positivity
  have lt : k < 4 ^ g := by omega
  have guest {y} (hy : y ≤ 64 * k + n + 2) : (64 * κ + u + 2) ^ b * y ≤ (64 * k + n + 2) ^ (b + 1) :=
    Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) hy
  have time : _ ≤ T * (numberWords n g + x) := (hd k n g lt _ N s (guest (y := 8 * k + 11) (by omega))
    (Nat.pow_clog_lt_mul (by decide) (by omega)).le (Nat.pow_clog_lt_mul (by decide) (by omega)).le).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (d.le_add_right (b + 1)))))
  have gates : 10 * (N + (64 * κ + u + 2) ^ b) * (V.size + 1) ≤ T :=
    calc _ ≤ (N + 1) * (V.size + 1) * ((64 * κ + u + 2) ^ b * 10) := by
          nlinarith [Nat.mul_le_mul_left (N * (V.size + 1)) pos]
      _ ≤ _ := Nat.mul_le_mul (by gcongr)
          ((guest (by omega)).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left ..)))
  clear_value n g T
  have h := reads_level (e := a) (x := x) (C := C) (n := n) (by omega) lt
  obtain ⟨steps, text⟩ := h.le_steps (C₀ := C₀) (c := c) le_rfl
  have size : V.size + 1 ≤ 4 ^ g := by omega
  have third : 4 ^ n = 3 * (4 ^ n / 3) + 1 := (Nat.div_add_mod _ 3).symm.trans (by simp [Nat.pow_mod])
  refine ⟨lt, h, _, fit_given narrow (Nat.lt_add_of_pos_left (Nat.succ_pos _)) (le_trans ?_ (wide_many x n g)),
    size.trans (Nat.le_mul_of_pos_left _ two_pos), text, h.fixed_le _ (like_manyRounds ..) _, time, gates,
    fun R wf one q asked => ?_⟩
  · have : 4 ^ g ≤ 4 ^ n * 4 ^ g := Nat.le_mul_of_pos_left _ (by positivity)
    unfold Common.QuantumCircuit.size at size
    omega
  · obtain ⟨suits, room⟩ := suits (C := C) narrow (n := n) (by omega) size lt wf one asked
    exact ⟨suits.expands (R := 4 ^ n / 3) third (by unfold Template.size at one; omega) writes steps,
      room.trans_eq (mul_one _).symm⟩

attribute [local irreducible] OracleLaw.prob wrapAt Reduction.text Reads.fixed Reads.bound in
/-- The host writes the templates out if it is told the orders of magnitude of `N` and of a bound `s` for the size of
the given circuit, and so does a program that mirrors it; `B` bounds the number of gates. -/
theorem Ample.relays [Letters G] [Enc.Injective G] [Gates.Lawful G] {P : PolyOracleProgram} {w}
    (ample : Ample x G P.widthExponent P.timeExponent w) {α γ : Type} [Enc α] [Enc γ] [Enc.Injective γ] {u : ℕ} {ξ : α}
    {V : Common.QuantumCircuit G} {σ : V.State} {Q N s B : ℕ} {ok : Template G → Prop} {Φ : PMF (Option γ) → Prop}
    (hV : V.WellFormed) (hP : P.CoherentWithState u ξ V σ ok Q N Φ) {E} (asks : P.Asks u ξ (V.specWithState σ G) E)
    (size : V.size ≤ s) {κ input} (hx : Gives κ input ξ) :
    let k := κ + u + 1
    let n := Nat.clog 4 (3 * N + 2 * k + 2)
    let g := Nat.clog 4 (s + k + 1)
    let ω := numberWords n g + x
    let T := (N + 1) * (s + 1) * (64 * k + n + 2) ^ w.2.2
    let told := listingLevel k n g
    let words := input ++ 0 :: .replicate u 1 ++ listing (5 + x) ω V.lines
    (10 * (N + P.time κ u) * (V.size + 1) ≤ T → 10 * (N + P.time κ u) * (V.size + 1) ≤ B) →
    ∀ {W A ps found T' slow d}, W = ((manyRounds P.widthExponent x).total x).eval told →
    (HaltsWith (oracleAndCoin (64 * W)) (writer x w P).prog [told] (T * ω) words →
      Mirrors (64 * W) (P.width κ u) A ps found T' (writer x w P).prog [told] words (T * ω) slow) →
    PolyOracleProgram.Relays (5 + x) ω ⟨A, P.widthExponent, d⟩ P (glue G)
    V σ.1 κ u ps (64 * W)
    input found
      (fun _ => B) (fun _ => T') T' E Φ := by
  obtain ⟨_, C, C'⟩ := w
  obtain ⟨c₀, c₁, rfl : _ = _, ample⟩ := ample
  intro k n g ω T told words few W A ps found T' slow d total mirror
  have halts := hP.runs.halts κ input hx
  obtain ⟨lt, h, F, fit, given, text, fixed, time, gates, each⟩ := ample κ u N _ V size
  refine Expand.relays (parts := 1) h (reads_least P.widthExponent x C) hV hP asks hx rfl
    (classical_counting (classical_louder halts.1))
    (computes_counting_louder hx.1 halts (by unfold Bounded.time; positivity) _)
    (by simp [hx.1, Nat.add_assoc]; rfl) fit given text fixed time (total.trans h.total)
    (fun l _ sizes S mem wf => each S wf ((List.le_sum_of_mem (List.mem_map_of_mem mem)).trans sizes))
    (fun l wf asked sizes len => ⟨le_trans ?_ (few gates), asked, fun _ _ => min_le_left ..⟩) mirror
  calc _ ≤ (l.map fun S => 10 * (S.size + 1) * (V.size + 1)).sum :=
        List.sum_le_sum fun S hS => size_routine_le (wf S hS)
    _ = 10 * ((l.map Template.size).sum + l.length) * (V.size + 1) := by
        simp [List.sum_map_mul_right, List.sum_map_mul_left, List.sum_map_add]
    _ ≤ _ := by gcongr

attribute [local irreducible] PolyOracleProgram.Relays HaltsWith host Level.total in
theorem Ample.written [Letters G] [Enc.Injective G] [Gates.Lawful G] {P : PolyOracleProgram} {w}
    (ample : Ample x G P.widthExponent P.timeExponent w) {α γ : Type} [Enc α] [Enc γ] [Enc.Injective γ] {u : ℕ} {ξ : α}
    {V : Common.QuantumCircuit G} {σ : V.State} {Q N : ℕ} {ok : Template G → Prop} {Φ : PMF (Option γ) → Prop}
    (hV : V.WellFormed) (hP : P.CoherentWithState u ξ V σ ok Q N Φ) {E} (asks : P.Asks u ξ (V.specWithState σ G) E) :
    (writer x w P).Written x (glue G) ((manyRounds P.widthExponent x).total x) P u ξ V σ.1 N E Φ :=
  fun _ _ hx => ample.relays hV hP asks le_rfl hx id (d := w.2.2) rfl fun halts => .refl halts

/-- P02 Section 19.1, P03 Section 2.1: the circuits are written out in time linear in the size of the given circuit. -/
theorem exists_writesOut [Letters G] [Enc.Injective G] [Gates.Lawful G] [Letters.Fast G] (narrow : Narrow G x)
    (a b : ℕ) :
    ∃ᵈ w : BinaryTree × ℕ × ℕ, WritesOut G x a b (writer x w) := by
  obtain ⟨w, ample⟩ := exists_ample narrow a b
  refine ⟨w, ?_⟩
  obtain ⟨H, front, hosts⟩ := exists_host_writer x a b w
  exact ⟨H, front, w.2.2, glue G, (manyRounds a x).total x, fun A => ⟨hosts A,
    fun α γ _ _ _ u _ V σ ok Q N Φ hV hP E asks => Ample.written (P := ⟨A, a, b⟩) ample hV hP asks⟩⟩

omit [Enc G] in
theorem state_blank [Gates.Lawful G] (D : Common.QuantumCircuit G) : D.blank.state.1 = .basis 0 := by
  ext i j
  simp only [Common.QuantumCircuit.Advice.state, Common.QuantumCircuit.blank, Matrix.vecMulVec_apply, QState.basis,
    Pi.star_apply, Pi.single_apply, Matrix.of_apply, ite_and]
  split_ifs <;> simp

theorem coherentM_blank [Gates.Lawful G] {α γ : Type} [Enc α] [Enc γ] {P : PolyOracleProgram} {x : α}
    {D : Common.QuantumCircuit G} {Q N} {Φ : PMF (Option γ) → Prop} (hP : P.Coherent 0 x D Q N Φ G) :
    P.CoherentWithState 0 x D D.blank.state (⊤ : Template G → Prop) Q N Φ := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Common.QuantumCircuit.specWithState_blank]
  exacts [by simpa using hP.runs, hP.calls, hP.size]

/-! ## The time as a sum -/

/-- The host around `P` that sends a part for each third of a call. The data `w`: the two programs of the tree machine,
the exponent of their time, that of the number of gates for each call, and that of the time of the host. -/
@[expose] def writerPer (x : ℕ) (w : BinaryTree × ℕ × ℕ × ℕ) (P : PolyOracleProgram) : PolyOracleProgram :=
  ⟨silence ((hostPer P.widthExponent x w.2.2.1 w.2.1 w.1).plug (louder P.prog)), P.widthExponent, w.2.2.2⟩

omit [Gates.Matrices G] [Enc G] in
/-- The template has at least `N ≥ 1` calls, `O(N)` calls, tests, exchanges and registers, and at most `N M` steps. -/
structure _root_.QL.Common.Template.Sparse (S : Template G) (N M : ℕ) : Prop where
  pos : 1 ≤ N
  calls : N ≤ S.calls
  others : S.others ≤ 4 * N
  regs : S.registerCount ≤ N
  size : S.size ≤ N * M

private theorem wide_per (large : e < x) (j n g : ℕ) :
    4096 * (8 ^ j * (8 ^ n * 8 ^ g)) + 64 * (8 ^ j + 2) ^ e ≤ 2 ^ (64 * ((x + 1) * perCallWords j n g)) := by
  have base : 4096 * (8 ^ j * (8 ^ n * 8 ^ g)) ≤ 2 ^ (64 * perCallWords j n g) := by
    logs [show 3 * (j + n + g) + 12 ≤ 64 * perCallWords j n g by unfold perCallWords; omega]
  rw [mul_comm (x + 1), ← mul_assoc 64 (perCallWords ..), pow_mul]
  generalize 2 ^ (64 * perCallWords j n g) = Y at base
  logs [8 ^ j + 2 ≤ Y, 64 ≤ Y]

private theorem suits_per [Letters G] (narrow : Narrow G x) (large : e < x) {d j n g N : ℕ} {T : Template G}
    {V : Common.QuantumCircuit G} (hn : N + 1 ≤ 8 ^ n) (hg : V.size + 8 ^ j ≤ 8 ^ g) (le : j ≤ g)
    (wf : T.WellFormed V.inputQubits V.outputQubits) (regs : T.registerCount ≤ N) {q : BitVec (64 * (8 ^ j + 2) ^ e)}
    (hq : IsQuery q T) : Suits (dimsPer e x d C j n g le) T V ∧
      V.otherQubits * T.registerCount + (frame T V).further ≤
        (dimsPer e x d C j n g le).total * (T.registerCount + 1) := by
  have some (i : ℕ) : 1 ≤ 8 ^ i := Nat.one_le_pow _ _ (by decide)
  have one := some j
  have both : 8 ^ n * 8 ^ g ≤ 8 ^ j * (8 ^ n * 8 ^ g) := Nat.le_mul_of_pos_left _ one
  have rounds : 8 ^ n ≤ 8 ^ n * 8 ^ g := Nat.le_mul_of_pos_right _ (some g)
  have given : 8 ^ g ≤ 8 ^ n * 8 ^ g := Nat.le_mul_of_pos_left _ (some n)
  have words : x < (x + 1) * perCallWords j n g := x.lt_succ_self.trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have further : (frame T V).further = V.inputQubits + V.outputQubits + T.qubits + (V.otherQubits + 1) := rfl
  have wires : T.qubits ≤ 64 * (8 ^ j + 2) ^ e := T.wires_le.trans hq.1
  unfold Common.QuantumCircuit.size at hg
  have registers : V.otherQubits * T.registerCount ≤ 8 ^ n * 8 ^ g :=
    mul_comm V.otherQubits _ ▸ Nat.mul_le_mul (by omega) (by omega)
  refine ⟨⟨wf, hq.1, show V.size + 1 ≤ 64 * 8 ^ g by unfold Common.QuantumCircuit.size; omega,
    lines_routine wf ▸ fit_lines narrow words (routine T V)
      (le_trans (by rw [k_routine, b_routine]; omega) (wide_per large j n g)),
    fit_given narrow words (le_trans (by omega) (wide_per large j n g))⟩, ?_⟩
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Dims.le_total _ wires))
  change _ ≤ 1 * (T.qubits + 64 * 8 ^ g) * (T.registerCount + 1)
  have : V.otherQubits * T.registerCount ≤ 8 ^ g * T.registerCount := Nat.mul_le_mul_right _ (by omega)
  rw [further]
  ring_nf at this ⊢
  omega

/-- The gates of the given circuit count once for each call; the rest is linear in its number of qubits. -/
private theorem size_per_le [Letters G] {V : Common.QuantumCircuit G} {N M : ℕ} {S : Template G}
    (wf : S.WellFormed V.inputQubits V.outputQubits) (sparse : S.Sparse N M) :
    (routine S V).size ≤
      S.calls * (M + 9 + (26 * (V.inputQubits + V.outputQubits + V.otherQubits) + V.steps.length)) := by
  obtain ⟨pos, calls, others, regs, size⟩ := sparse
  have steps := length_circuit_le wf
  have gates : V.gates.length ≤ V.steps.length := List.length_filterMap_le ..
  calc _ ≤ N * (M + 9 + 26 * (V.inputQubits + V.outputQubits + V.otherQubits)) + S.calls * V.steps.length := by
        rw [Density.Routine.size, length_out]
        change V.otherQubits * S.registerCount + (V.inputQubits + V.outputQubits + S.qubits + (V.otherQubits + 1)) +
          _ + _ ≤ _
        unfold Template.size at size
        grw [steps, others, gates, regs]
        nlinarith [Nat.mul_le_mul_right (V.inputQubits + V.outputQubits + V.otherQubits) pos,
          Nat.zero_le (N * V.inputQubits), Nat.zero_le (N * V.outputQubits)]
    _ ≤ _ := by
        grw [calls]
        exact le_of_eq (by ring)

variable (G x) in
/-- Suppose that `P` asks for at most `Q / N` templates, whatever the oracle answers, and each has `O(N)` calls and a
polynomial number of steps for each of its calls. Told the orders of magnitude of the length of the input, of `N` and of
a bound `s` for the size of the circuit, the host with the data `w` pays for each call that is made a constant times
`s` PLUS a polynomial; this covers its sizes. A program that mirrors the host writes the templates out. -/
@[expose] def Thrifty [Letters G] [Gates.Lawful G] (P : PolyOracleProgram) (d : ℕ) (w : BinaryTree × ℕ × ℕ × ℕ) :
    Prop :=
  ∀ {α γ : Type} [Enc α] [Enc γ] [Enc.Injective γ] {ξ : α} {V : Common.QuantumCircuit G} {Q N₀ N : ℕ}
    {Φ : PMF (Option γ) → Prop} {bd}
    {t : Alg (Ask (Template G) fun _ => List Bool) (Option γ)},
    V.WellFormed → P.Coherent 0 ξ V Q N₀ Φ G → P.Executes 0 ξ bd t →
    t.wp ((Laws.on ⊤).fn (Sum.elim (fun _ => 0) fun _ => (N : ℝ≥0∞))) 0 0 ≤ Q → 1 ≤ N →
    (P.Asks 0 ξ (V.spec G) fun l => ∀ S ∈ l, ∃ N' ≤ N, S.Sparse N' (((bitsOf ξ).length + 2) ^ d)) →
    ∀ E, P.Asks 0 ξ (V.spec G) E → ∀ s j input, V.size ≤ s → Gives (8 ^ j) input ξ →
    let n := Nat.clog 8 (N + 1)
    let g := Nat.clog 8 (s + 8 ^ j)
    let ω := (x + 1) * perCallWords j n g
    let time (calls : ℕ) := (calls + 1) * ((64 * 8 ^ j + n + 2) ^ w.2.2.2 + 2 ^ w.2.2.2 * s) * ω
    let width := (perCall P.widthExponent x w.2.2.1).total x
    let words := input ++ listing (5 + x) ω V.lines
    n ≤ 8 ^ j → ∀ {W}, W = width.eval (perCallLevel j n g) →
    (perCallLevel j n g ≤ time 0 ∧ 64 * W ≤ time 0 ∧ (V.size + 1) * ω ≤ time 0) ∧ ∀ {A ps found T' slow C'},
    Monotone slow → (HaltsWith (oracleAndCoin (64 * W)) (writerPer x w P).prog [perCallLevel j n g] (time Q) words →
      Mirrors (64 * W) (P.width (8 ^ j) 0) A ps found T' (writerPer x w P).prog [perCallLevel j n g] words (time Q)
        slow) →
    PolyOracleProgram.Relays (5 + x) ω ⟨A, P.widthExponent, C'⟩ P (glue G) V (.basis 0) (8 ^ j) 0 ps (64 * W)
      input found
      (fun l => (l.map Template.calls).sum *
        ((64 * 8 ^ j + 2) ^ d + 9 + (26 * (V.inputQubits + V.outputQubits + V.otherQubits) + V.steps.length)))
      (fun l => slow (time (l.map Template.calls).sum)) T' E Φ

attribute [local irreducible] OracleLaw.prob wrapAt Reduction.text Reads.fixed Reads.bound in
/-- There are data with which the host is thrifty. -/
theorem exists_thrifty [Letters G] [Enc.Injective G] [Gates.Lawful G] [Letters.Fast G] (narrow : Narrow G x)
    (P : PolyOracleProgram) (large : P.widthExponent < x) (d : ℕ) :
    ∃ᵈ w : BinaryTree × ℕ × ℕ × ℕ, Thrifty x G P d w := by
  obtain ⟨c₀, c₁, C₀, writes⟩ := exists_writes_visit G x
  let c := c₀ ⫶ c₁ ⫶ .nil
  let C := C₀ + (textSize c).size
  obtain ⟨b, fast⟩ := exists_timePer_le P.widthExponent x (d + P.widthExponent + 1) C
    ((reads_leastPer (min P.widthExponent 1) x 1 0).bound (perCall P.widthExponent x (d + P.widthExponent + 1)) C c)
      (P.timeExponent + 2)
  refine ⟨(c, C, d + P.widthExponent + 1, b),
    fun {α γ _ _ _ ξ V Q N₀ N Φ bd t} hV coherent executes few pos sparse E asked s j input size hx => ?_⟩
  let m := Q / N
  have calls : m * N ≤ Q := Nat.div_mul_le_self ..
  have count {κ l o} (run : t.Shown (askDisplay bd (P.width κ 0)) l (some o)) : (logOf (l.map (·.1))).length ≤ m :=
    (Nat.le_div_iff_mul_le pos).2 (length_logOf_le few run)
  have asks : P.Asks 0 ξ (V.specWithState V.blank.state G) fun l =>
      E l ∧ l.length ≤ m ∧ ∀ S ∈ l, ∃ N' ≤ N, S.Sparse N' (((bitsOf ξ).length + 2) ^ d) := by
    rw [Common.QuantumCircuit.specWithState_blank]
    intro κ input hx K hK
    have halts := coherent.runs.halts κ input hx
    refine prob_eq_one_of_imp (prob_inf halts (asks_and coherent.runs.halts asked sparse κ input hx K hK)
      (B := (·.length ≤ m)) (prob_of_executes halts (executes κ input hx) K (A := fun _ log => log.length ≤ m)
        fun _ _ _ run _ => count run)) ?_
    rintro r ⟨⟨l, hl, asked, sparse⟩, len⟩
    exact ⟨l, hl, asked, hl.length_eq ▸ len, sparse⟩
  have hP := coherentM_blank coherent
  rw [← state_blank]
  intro n g ω spent width found padded W total
  have halts := hP.runs.halts _ input hx
  have some (i : ℕ) : 1 ≤ 8 ^ i := Nat.one_le_pow _ _ (by decide)
  have hn : N + 1 ≤ 8 ^ n := Nat.le_pow_clog (by decide) _
  have hg : V.size + 8 ^ j ≤ 8 ^ g := (Nat.add_le_add_right size _).trans (Nat.le_pow_clog (by decide) _)
  have le : j ≤ g := (Nat.pow_le_pow_iff_right (by decide)).1 (le_of_add_le_right hg)
  have most : 8 ^ n ≤ 8 * (N + 1) := (Nat.pow_clog_lt_mul (by decide) (by omega)).le
  have counted q c few : _ ≤ spent c := fast j n g le _ s c q (time_louder_le (P := P) _)
    (Nat.pow_clog_lt_mul (by decide) (by linarith [some j])).le few
  clear_value n g
  have h := reads_perCall (e := P.widthExponent) (x := x) (C := C) (d := d + P.widthExponent + 1) le padded
  obtain ⟨steps, text⟩ := h.le_steps (C₀ := C₀) (c := c) le_rfl
  have short : ((bitsOf ξ).length + 2) ^ d ≤ (64 * 8 ^ j + 2) ^ d := by
    have := hx.2.length_le
    rw [List.length_ofFn] at this
    gcongr
  have words : x < ω := x.lt_succ_self.trans_le (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  let D := dimsPer P.widthExponent x (d + P.widthExponent + 1) C j n g le
  have padded {i} (hi : i ≤ d + P.widthExponent + 1) :
      (64 * 8 ^ j + 2) ^ i ≤ (64 * 8 ^ j + 2) ^ (d + P.widthExponent + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) hi
  have rounds {S : Template G} {N'} (sparse : S.Sparse N' (((bitsOf ξ).length + 2) ^ d)) :
      S.registerCount + 1 ≤ S.rounds D.n ∧ S.rounds D.n ≤ 15 * N' + 4 := by
    obtain ⟨-, calls, others, regs, size⟩ := sparse
    have : S.steps.length / D.n ≤ N' := Nat.div_le_of_le_mul ((le_of_add_le_right size).trans ((mul_comm ..).trans_le
      (Nat.mul_le_mul_right _ ((short.trans (padded (by omega))).trans (le_add_right (Nat.le_add_left ..))))))
    have := S.calls_le_others
    unfold Template.rounds
    generalize S.steps.length / D.n = rows at *
    omega
  have all : m * (2 ^ D.K + 1) ≤ 272 * Q :=
    calc _ ≤ m * (272 * N) := Nat.mul_le_mul_left _ ((parts_per_le n).trans (by omega))
      _ ≤ _ := (mul_left_comm ..).trans_le (Nat.mul_le_mul_left _ calls)
  obtain ⟨level, query, records⟩ := h.le_time _ _ 0
  have start := counted 0 0 le_rfl
  refine ⟨⟨level.trans start, (total.trans h.total ▸ query).trans start, le_trans (Nat.mul_le_mul_right _
    (show _ ≤ 64 * 8 ^ g by linarith [some j])) (records.trans start)⟩, fun mono mirror => ?_⟩
  refine relays (parts := (·.rounds D.n)) h (reads_leastPer P.widthExponent x _ C) hV hP asks hx rfl
    (classical_louder halts.1)
    (computes_louder_of_executes halts (executes _ input hx) (fun _ _ => count) _) hx.1
    (fit_given narrow words ?_) (show _ ≤ 64 * 8 ^ g by linarith [some j]) text (h.fixed_le _ (like_perCall ..) _)
    (counted _ Q all) (total.trans h.total) (fun l ⟨_, _, sparse⟩ _ S mem wf q asked => ?_)
    (fun l wf ⟨asked, _, sparse⟩ _ _ =>
      ⟨(List.sum_le_sum fun S mem => ?_).trans_eq (List.sum_map_mul_right l Template.calls _), asked,
        fun q few => (min_le_right ..).trans (mono (counted q _ (few.trans ((List.sum_le_sum fun S mem => ?_).trans_eq
          (List.sum_map_mul_left l Template.calls _)))))⟩) mirror
  · calc _ ≤ 4096 * 8 ^ g := by unfold Common.QuantumCircuit.size at hg; linarith [some g, Nat.zero_le (8 ^ j)]
      _ = 2 ^ (3 * g + 12) := by rw [pow_add, pow_mul]; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (le_trans (by unfold perCallWords; omega)
        (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ x.succ_pos)))
  · obtain ⟨N', less, sparse⟩ := sparse S mem
    obtain ⟨suits, room⟩ :=
      suits_per (C := C) (d := d + P.widthExponent + 1) narrow large hn hg le wf (sparse.regs.trans less) asked
    refine ⟨suits.expands_visit rfl ((rounds sparse).2.trans ?_)
      (le_trans ?_ (Nat.mul_le_mul_left 2 (padded (i := P.widthExponent + 1) (by omega)))) writes steps,
      room.trans (Nat.mul_le_mul_left _ (rounds sparse).1)⟩
    · rw [show D.K = 3 * n + 4 from rfl, pow_add, pow_mul, show 2 ^ 3 = 8 from rfl]
      omega
    · change 64 * (8 ^ j + 2) ^ P.widthExponent ≤ _
      rw [pow_succ', ← mul_assoc]
      gcongr <;> linarith [some j]
  · obtain ⟨N', -, sparse⟩ := sparse S mem
    exact (size_per_le (wf S mem) sparse).trans (by gcongr)
  · obtain ⟨N', -, sparse⟩ := sparse S mem
    have := And.intro sparse.pos sparse.calls
    exact (rounds sparse).2.trans (by omega)

omit [Gates.Matrices G] in
theorem exists_narrow [Gates.Bounded G] : ∃ᵈ x : ℕ, Narrow G x := by
  obtain ⟨k, hk, bound⟩ := Gates.Bounded.exists_bound (G := G)
  obtain ⟨d, hd⟩ := (hk (Γ := .mk Unit (fun _ => .nil) fun _ => 0)).exists_le
  have le : k ≤ 2 ^ d := hd ()
  refine ⟨2 ^ d, fun g => ⟨by have := (bound g).1; omega, Nat.lt_pow_two_of_testBit _ fun i hi => ?_⟩⟩
  have := (bound g).2
  have := length_bitsOf g
  rw [gateNumber, natOfBits, List.testBit_foldr_bit, List.getD_eq_default _ _ (by omega)]

omit [Gates.Matrices G] in
theorem Narrow.mono (h : Narrow G x) {y : ℕ} (le : x ≤ y) : Narrow G y := fun g =>
  ⟨(h g).1.trans (by omega), (h g).2.trans_le (Nat.pow_le_pow_right two_pos (by omega))⟩

end QL.Expand
