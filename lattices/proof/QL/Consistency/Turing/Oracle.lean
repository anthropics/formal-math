/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Exchanges
import QL.Machine.Events.Occurs
public import QL.Given.Turing.Tape
public import Mathlib.InformationTheory.Hamming
public import Mathlib.Algebra.RingQuot
public import Mathlib.RingTheory.FreeCommRing
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import QLStatement.Base.Model.Complexity
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.Algebra.Module.ZLattice.Basic
public import QLStatement.Base.Machine.Guest.Plugged
public import QLStatement.Base.Tie.Run.Letters
public import QLStatement.Base.Tie.Text.Expected
public import QLStatement.Cited.ALS21
public import QLStatement.Base.Routines.Elimination
public import QLStatement.Base.Lattice.Sublattices
public import QLStatement.Base.Lattice.Coordinates
public import QLStatement.Base.Math.Series
public import QLStatement.Base.Routines.MV13.Voronoi
public import QLStatement.Cited.Text.Lattice.Mic08
public import QLStatement.Base.Routines.CoinMap
public import QLStatement.Base.Routines.Prime
public import QLStatement.Base.Tie.Guest.Called
public import QLStatement.Base.Tie.Guest.Clocked
public import PaperDetails.Common.NearGaussian
public import QLStatement.Base.Data.Chunks
public import QLStatement.Base.Tie.Party.Course
public import QL.Quantum.Registers.Tape
import QL.Given.Turing.Oracle
import QL.Given.Interp.Until
import QL.Given.Interp.Coin
import QL.Machine.Runs.Markov
import QL.Data.Read.Reads
import QL.Data.Matrix.Linear
meta import Lean.LabelAttribute
meta import Lean.Elab.Tactic.ElabTerm
import QL.Given.Programs.Basic
import QL.Close.Short.ToPoly
import QL.Close.Words.Shapes
import QL.Close.Short.FP
public import QL.Poly.Given.Arguments

/-! # Programs with coin and oracle are probabilistic oracle Turing machines

The machine is given the string of the input, writes the strings of the queries, is handed the strings of the answers
and writes the string of the output. Its time is polynomial in that of the program, run by run: nothing is assumed of
the runs that take longer or do not halt. -/

namespace QL

open Common Cryptography ProgramTable Crypto
open scoped ENNReal

/-! ## Machines whose time is claimed for some oracles only -/

public section

namespace OracleTuring

variable {I γ : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] [Enc γ] {k : ℕ} {Q : Type} (M : OracleTuring k Q) (τ : ℕ)
  (x : BitSequence) (W : ℕ)

/-- With every oracle of `L`, the machine halts within `τ` steps with probability one, and the law of its output
satisfies `Φ`. -/
@[expose] def RunsOn (L : OracleClass I O) (Φ : PMF (Option γ) → Prop) : Prop :=
  ∀ K : StringOracle, K.Obeys W L → (M.law τ x K).map (·.1) none = 0 ∧
    ∃ μ, Φ μ ∧ ∀ y, (M.law τ x K).map (·.1) (some (bitsOf y)) = μ (some y)

/-- With every oracle of `L`, the machine writes each output within `τ` steps at least as often as some law that
satisfies `Φ` says. -/
@[expose] def Attains (L : OracleClass I O) (Φ : PMF (Option γ) → Prop) : Prop :=
  ∀ K : StringOracle, K.Obeys W L → ∃ μ, Φ μ ∧ ∀ y, μ (some y) ≤ (M.law τ x K).map (·.1) (some (bitsOf y))

end OracleTuring

end

/-! ## Words and strings -/

section
variable {W : ℕ}

public section

namespace StringOracle

/-- The string of the tree with which the word begins. -/
@[expose] def spell (q : BitVec W) : BitSequence := (BinaryTree.parse (bitList q)).prefixCode

/-- An answer as a word. -/
@[expose] def pad (W : ℕ) (a : BitSequence) : BitVec W := if a = [] then .allOnes W else word W a

/-- … and back. -/
@[expose] def unpad (a : BitVec W) : BitSequence := if a = .allOnes W then [] else spell a

/-- The exchanges as strings. -/
@[expose] def spellLog (l : List (BitVec W × BitVec W)) : List (BitSequence × BitSequence) :=
  l.map fun e => (spell e.1, unpad e.2)

/-- The oracle on strings as an oracle on words. -/
@[expose] noncomputable def onWords (K : StringOracle) (W : ℕ) : AnswerLaw W :=
  fun t q => (K (spellLog t.base.log) (spell q)).map (pad W)

/-- The string of the output; it is empty if there is none. -/
@[expose] noncomputable def spellOut (r : BitVec W) : BitSequence :=
  (said r : Option BinaryTree).elim [] BinaryTree.prefixCode

end StringOracle

end

end

open StringOracle

section
variable {W : ℕ}

theorem spell_eq {α : Type} [Enc α] {q : BitVec W} {y : α} (h : Holds q y) : spell q = bitsOf y := by
  obtain ⟨l, e⟩ := h
  rw [spell, ← e, bitsOf_eq, BinaryTree.parse_prefixCode_append]

theorem prefixCode_ne_nil (v : BinaryTree) : v.prefixCode ≠ [] := by cases v <;> simp [BinaryTree.prefixCode]

theorem pad_bitsOf {α : Type} [Enc α] (y : α) : pad W (bitsOf y) = word W (bitsOf y) :=
  ite_eq_right (bitsOf_eq y ▸ prefixCode_ne_nil _)

theorem holds_pad {α : Type} [Enc α] {a : BitSequence} (tree : a = [] ∨ ∃ v : BinaryTree, a = bitsOf v) {y : α}
    (fits : bitSize y ≤ W) :
    Holds (pad W a) y ↔ a = bitsOf y := by
  obtain rfl | ⟨v, rfl⟩ := tree
  · exact iff_of_false (not_holds_allOnes y) (bitsOf_eq y ▸ (prefixCode_ne_nil _).symm)
  · have same : Holds (word W (bitsOf v)) y ↔ Holds (word W (bitsOf v)) (enc y) := by simp only [Holds, bitsOf_enc]
    rw [pad_bitsOf, same, holds_word_iff (bitsOf_enc y ▸ fits), ← bitsOf_enc y]
    exact ⟨fun e => e ▸ rfl, fun e => eq_of_bitsOf_prefix (e ▸ List.prefix_rfl) List.prefix_rfl⟩

theorem unpad_pad {a : BitSequence} (short : a.length ≤ W) (tree : a = [] ∨ ∃ v : BinaryTree, a = bitsOf v) :
    unpad (pad W a) = a := by
  obtain rfl | ⟨v, rfl⟩ := tree
  · exact ite_eq_left rfl
  · have holds := (holds_pad (.inr ⟨v, rfl⟩) short).2 rfl
    rw [unpad, ite_eq_right fun ones => not_holds_allOnes v (ones ▸ holds), spell_eq holds]

/-- The query is put as a string, and the answer is written as a word. -/
def askString (q : BitVec W) : Process (functionInterface BitSequence BitSequence) (BitVec W) :=
  (Process.query (S := functionInterface BitSequence BitSequence) (spell q)).bind fun a => .ret (pad W a)

theorem spellOut_eq {γ : Type} [Enc γ] {r : BitVec W} {y : γ} : spellOut r = bitsOf y ↔ Says r y := by
  have tree (v : Option BinaryTree) : v.elim [] BinaryTree.prefixCode = bitsOf y ↔ v = some (enc y) := by
    cases v
    · simpa [bitsOf_eq] using prefixCode_ne_nil _
    · simp only [bitsOf_eq, Option.elim_some, Option.some_inj]
      exact ⟨fun e => by rw [← BinaryTree.parse_prefixCode (enc y), ← e, BinaryTree.parse_prefixCode], congrArg _⟩
  simp only [spellOut, tree, said_eq_some, Says, bitsOf_enc]

/-- More bits spell the same, if these spell anything. -/
theorem spellOut_result (C : Prog.Store) {m m' : ℕ} (wider : m ≤ m') :
    spellOut (C.result m) = [] ∨ spellOut (C.result m') = spellOut (C.result m) := by
  rcases now : (said (C.result m) : Option BinaryTree) with _ | v
  · exact .inl (by simp [spellOut, now])
  · have spelt := said_eq_some.1 now
    exact .inr ((spellOut_eq.2 (says_result wider spelt)).trans (spellOut_eq.2 spelt).symm)

/-- The output is read from the given number of bits, or else from as many as the cells can fill. -/
noncomputable def reader (bits : Option ℕ) (C : Memory) : BitSequence :=
  spellOut (readBits C.word (C.areg 0) (bits.getD (128 * C.mem.length)))

theorem reader_eq {C : Memory} {A : Finset ℕ} (cells : ∀ a, C.word a ≠ 0 → a ∈ A) {j m : ℕ} {bits : Option ℕ}
    (long : 128 * A.card ≤ j) (enough : bits.elim (j ≤ m) (· = m)) :
    reader bits C = spellOut (readBits C.word (C.areg 0) m) := by
  obtain _ | _ := bits
  swap
  · exact enough ▸ rfl
  have same (v : BinaryTree) : Says C.written v ↔ Says (readBits C.word (C.areg 0) m) v :=
    ⟨fun spelt => (Tape.shows_of_says spelt).says
      (((Tape.shows_of_says spelt).bitSize_lt cells).trans_le (long.trans enough)), C.says_written⟩
  exact congrArg (Option.elim · _ _) (Option.ext fun v => said_eq_some.trans ((same v).trans said_eq_some.symm))

variable {I : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] {L : OracleClass I O} {K : StringOracle}

theorem StringOracle.Obeys.onWords (h : K.Obeys W L) : Common.Obeys (K.onWords W) L := fun t q x query => by
  obtain ⟨μ, mem, law⟩ := h.law (spellLog t.base.log) x
  refine ⟨μ, mem, fun y fits => ?_⟩
  rw [StringOracle.onWords, spell_eq (query.2 ▸ holds_word query.1 : Holds q x), PMF.toOuterMeasure_map_apply,
    ← law y fits, ← PMF.toOuterMeasure_apply_singleton]
  refine PMF.toOuterMeasure_apply_eq_of_inter_support_eq _ (Set.ext fun a => and_congr_left fun possible => ?_)
  exact holds_pad (h.short _ _ a possible).2 fits

theorem StringOracle.Short.mono (h : K.Short W) {W' : ℕ} (wider : W ≤ W') : K.Short W' :=
  fun l s a possible => (h l s a possible).imp_left (·.trans wider)

theorem StringOracle.Short.run_askString (h : K.Short W) (t : Transcript (oracleAndCoin W)) (q) :
    (askString q).run (fun s l => (K l s).map fun a => (a, (s, a) :: l)) (spellLog t.base.log) =
      (K.onWords W t q).map fun a => (a, spellLog ((q, a) :: t.base.log)) := by
  same_draws [askString, Process.run_bind, Process.run_query (S := functionInterface BitSequence BitSequence),
    StringOracle.onWords] with a
  simp [spellLog, unpad_pad (h _ _ a ha).1 (h _ _ a ha).2]

/-- Answers that have at most `W` bits more than a polynomial in the length of the query. -/
abbrev Brief (c W : ℕ) : AllowedAnswers (functionInterface BitSequence BitSequence) :=
  fun s a : BitSequence => a.length ≤ (s.length + 2) ^ c + W

theorem StringOracle.Short.serves (short : K.Short W) {c : ℕ} :
    Process.Serves (Brief c W) ⊤ (fun s l => (K l s).map fun a => (a, (s, a) :: l)) ⊤ := fun s l _ _ r hr => by
  obtain ⟨a, possible, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact ⟨le_add_left (short l s a possible).1, trivial⟩

/-- Consistency: such oracles exist if every query has an answer. -/
public theorem StringOracle.exists_obeys [Enc.Injective I] [∀ q, Enc.Injective (O q)] (L : OracleClass I O)
    [total : L.Total] (W : ℕ) :
    ∃ K : StringOracle, K.Obeys W L := by
  classical
  let write {q} (o : Option (O q)) : BitSequence := (o.filter (bitSize · ≤ W)).elim [] bitsOf
  let K (s : BitSequence) : PMF BitSequence :=
    if h : ∃ q : I, bitsOf q = s then (total.nonempty h.choose).some.map write else .pure []
  have answer (q : I) : K (bitsOf q) = (total.nonempty q).some.map write := by
    have query : ∃ q' : I, bitsOf q' = bitsOf q := ⟨q, rfl⟩
    have same : query.choose = q := eq_of_bitsOf_prefix ⟨[], by simp [query.choose_spec]⟩ List.prefix_rfl
    simp only [K]
    rw [dite_eq_left query, same]
  have written {q} (o : Option (O q)) : write o = [] ∨ ∃ y ∈ o, bitSize y ≤ W ∧ write o = bitsOf y := by
    obtain _ | y := o
    · exact .inl rfl
    · by_cases fits : bitSize y ≤ W <;> simp [write, Option.filter, fits]
  refine ⟨fun _ => K, fun _ s a possible => ?_, fun _ q => ⟨_, (total.nonempty q).some_mem, fun y fits => ?_⟩⟩
  · by_cases query : ∃ q : I, bitsOf q = s
    · obtain ⟨q, rfl⟩ := query
      obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (answer q ▸ possible)
      obtain empty | ⟨y, -, fits, spelt⟩ := written o
      · simp [empty]
      · exact spelt ▸ ⟨fits, .inr ⟨enc y, (bitsOf_enc y).symm⟩⟩
    · simp_all [K]
  · rw [answer, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      ← PMF.toOuterMeasure_apply_singleton]
    refine congrArg _ (Set.ext fun o => ⟨fun same => ?_, by rintro rfl; simp [write, Option.filter, fits]⟩)
    obtain empty | ⟨z, rfl, -, spelt⟩ := written o
    · exact (prefixCode_ne_nil _ (same.symm.trans empty)).elim
    · exact congrArg some (eq_of_bitsOf_prefix (spelt.symm.trans same ▸ List.prefix_rfl) List.prefix_rfl)

/-- The machine that halts at once and leaves its input as it is. -/
public abbrev OracleTuring.idle : OracleTuring 0 Unit := ⟨⟨(), fun _ r => (.inr true, fun i => (r i, 0))⟩, ()⟩

theorem OracleTuring.law_idle (τ : ℕ) (x : BitSequence) (K : StringOracle) :
    idle.law τ x K = .pure (if τ = 0 then none else some x, []) := by
  cases τ <;> simp [law, party, play, Turing.step, Turing.string_tape]

/-- Consistency: it does not return what the input does not spell, if every query has an answer. -/
public theorem OracleTuring.not_runs_idle [Enc.Injective I] [∀ q, Enc.Injective (O q)] [L.Total] {γ : Type}
    [Enc γ] {y : γ} {x : BitSequence} (other : x ≠ bitsOf y) (τ : ℕ) : ¬idle.Runs τ x W L (· = .pure (some y)) ∧
      ¬idle.RunsOn τ x W L (· = .pure (some y)) ∧ ¬idle.Attains τ x W L (· = .pure (some y)) := by
  obtain ⟨K, obeys⟩ := StringOracle.exists_obeys L W
  have never : (idle.law τ x K).map (·.1) (some (bitsOf y)) = 0 := by
    cases τ <;> simp [law_idle, PMF.pure_map, other.symm]
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, rfl, law⟩ := h.output K obeys
    simpa [never] using law y
  · obtain ⟨-, _, rfl, law⟩ := h K obeys
    simpa [never] using law y
  · obtain ⟨_, rfl, law⟩ := h K obeys
    simpa [never] using law y

/-- Consistency: the law of the queries of a non-adaptive machine is the same for all oracles that are `Short`. -/
public theorem OracleTuring.NonAdaptive.law_eq {k τ : ℕ} {Q : Type} {M : OracleTuring k Q} {x : BitSequence}
    (h : M.NonAdaptive τ x W) {K K' : StringOracle} (short : K.Short W) (short' : K'.Short W) :
    (M.law τ x K).map (·.2.map (·.1)) = (M.law τ x K').map (·.2.map (·.1)) := by
  simp only [OracleTuring.law, party, Process.run_draw, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨z, hz⟩ := ((M.onTape τ x r).run K.logging []).support_nonempty
  have fixed {K' : StringOracle} (short' : K'.Short W) :
      ((M.onTape τ x r).run K'.logging []).map (·.2.map (·.1)) = .pure (z.2.map (·.1)) :=
    PMF.eq_pure_of_support fun l possible =>
      have ⟨z', hz', same⟩ := (PMF.mem_support_map_iff ..).1 possible
      same ▸ h r K' K short' short z' hz' z hz
  rw [fixed short, fixed short']

/-- The machine that calls the oracle again and again: each answer is the next query. -/
public abbrev OracleTuring.echo : OracleTuring 0 Unit := ⟨⟨(), fun _ r => (.inr false, fun i => (r i, 0))⟩, ()⟩

/-- Consistency: its queries are adaptive. -/
public theorem OracleTuring.not_nonAdaptive_echo (x : BitSequence) : ¬echo.NonAdaptive 4 x 3 := fun h => by
  have law (a : BitSequence) : ((echo.onTape 4 x []).run (StringOracle.logging fun _ _ => .pure a) []) =
      .pure (none, [(a, a), ([], a)]) := by
    have blank : Turing.tapes (k := 1) x [] 2 = [] := rfl
    simp [Process.run, play, Turing.step, Turing.string_tape, PMF.pure_map, blank]
  have short (a : BitSequence) (tree : a = [] ∨ a = bitsOf BinaryTree.nil) :
      StringOracle.Short (fun _ _ => .pure a) 3 := by
    intro _ _ _ possible
    obtain rfl := PMF.eq_of_mem_support_pure possible
    obtain rfl | rfl := tree
    exacts [⟨by decide, .inl rfl⟩, ⟨by decide, .inr ⟨_, rfl⟩⟩]
  have same := h [] _ _ (short _ (.inl rfl)) (short _ (.inr rfl)) _ (law _ ▸ (PMF.mem_support_pure_iff ..).2 rfl) _
    (law _ ▸ (PMF.mem_support_pure_iff ..).2 rfl)
  have empty : [] = bitsOf BinaryTree.nil := (List.cons.inj same).1
  exact prefixCode_ne_nil _ empty.symm

end

/-! ## The machine for a program -/

/-- Of two complementary events, each of which has become more likely, neither has. -/
theorem le_of_compl {a a' b b' : ℝ≥0∞} (one : 1 ≤ a + b) (le : b ≤ b') (most : a' + b' ≤ 1) : a' ≤ a :=
  ENNReal.le_of_add_le_add_right (ne_top_of_le_ne_top ENNReal.one_ne_top (le_add_self.trans most))
    (most.trans (one.trans (by gcongr)))

section
variable {P : Prog Machine.Names Empty} {ps : List ℕ} {input : List Word} {c W m m' T τ k : ℕ} {Q : Type}
  {M : OracleTuring k Q} {x : BitSequence} {κ : AnswerLaw W}

theorem mean_one_le (A : BitVec m → Prop) : (κ.law.mean (m := m) P ps T input fun _ => 1) ≤
    κ.law.prob P ps T input (A ·.out) + κ.law.prob P ps T input (¬A ·.out) := by
  refine le_trans (OracleLaw.mean_mono fun r => ?_) OracleLaw.mean_add_le
  by_cases A r.out <;> simp [*]

theorem prob_top : κ.law.prob (m := m') P ps T input ⊤ = κ.law.mean (m := m) P ps T input fun _ => 1 := by
  simpa [OracleLaw.prob] using OracleLaw.mean_side fun _ _ => 1

theorem one_le_prob_add (sure : κ.law.prob (m := m') P ps T input ⊤ = 1) (A : BitVec m → Prop) :
    1 ≤ κ.law.prob P ps T input (A ·.out) + κ.law.prob P ps T input (¬A ·.out) :=
  (sure.symm.trans prob_top).trans_le (mean_one_le A)

variable (P ps input W m T) in
/-- The program as a party that gives up if it has not halted within `T` steps; the output is read from `m` bits. -/
noncomputable abbrev inTime : Process (functionInterface BitSequence BitSequence) (Option BitSequence) :=
  ending (withCoin askString) (P.tree (Machine.askSig W) 0 0 (.start ps input) T) fun l =>
    if l.2.steps ≤ T then some (spellOut (l.1.result m)) else none

variable (M τ x P ps input c W m T) in
/-- The machine acts as the program in the runs that halt within `T` steps, also on each random tape. -/
structure OracleTuring.Mimics : Prop extends (M.party τ x).Outlasts (Brief c W) (inTime P ps input W m T) where
  onTape : ∀ r, (M.onTape τ x r).Outlasts (Brief c W) ((inTime P ps input W m T).tape r)

namespace OracleTuring.Mimics

variable (h : M.Mimics P ps input c W m T τ x)
include h

theorem ends (halts : HaltsWith (oracleAndCoin W) P ps T input) :
    ¬(M.party τ x).CanReturn (fun _ (a : BitSequence) => a.length ≤ W) none := fun out =>
  have never := not_out_ending (Prog.Classical.tree halts.1 T)
    ((Tape.haltsWith_iff.1 halts).2.mono fun _ _ _ => by rw [ite_eq_left (by omega)]; nofun)
  never ((h.near never).out _ (out.mono fun _ _ => le_add_left))

section
variable {σ : Type} {H : BitSequence → σ → PMF (BitSequence × σ)} (serves : Process.Serves (Brief c W) ⊤ H ⊤)
  {φ : Log W → σ} (answers : ∀ (t : Transcript (oracleAndCoin W)) q,
    (askString q).run H (φ t.base.log) = (κ t q).map fun a => (a, φ ((q, a) :: t.base.log)))
include serves answers

theorem mean_le {f : BitVec m' → σ → ℝ≥0∞} {g : BitSequence → σ → ℝ≥0∞}
    (le : ∀ (C : Prog.Store) s, f (C.result m') s ≤ g (spellOut (C.result m)) s) :
    κ.law.mean P ps T input (fun r => f r.out (φ r.side.base.log)) ≤
      ∑' z, (M.party τ x).run H (φ []) z * z.1.elim 0 (g · z.2) :=
  (mean_le_ending (φ := fun t : Transcript (oracleAndCoin W) => φ t.base.log) (run_withCoin answers) le).trans
    (h.toOutlasts.mean_le serves ..)

open Classical in
/-- What is sure of the program is sure of the machine. -/
theorem surely {A : BitVec m' → σ → Prop} {B : BitSequence → σ → Prop}
    (imp : ∀ (C : Prog.Store) s, A (C.result m') s → B (spellOut (C.result m)) s)
    {E : RunOutcome (oracleAndCoin W) m' → Prop} (sure : κ.law.prob P ps T input E = 1)
    (event : ∀ r, E r → A r.out (φ r.side.base.log)) :
    ∀ z ∈ ((M.party τ x).run H (φ [])).support, ∃ s ∈ z.1, B s z.2 := by
  have one := (Tape.prob_eq_one_of_imp sure event).ge.trans (h.mean_le serves answers
    (f := fun r s => if A r s then 1 else 0) (g := fun r s => if B r s then 1 else 0) fun C s => by
      split
      exacts [ge_of_eq (ite_eq_left (imp C s ‹_›)), zero_le])
  exact fun _ => PMF.exists_of_one_le_tsum one

end

variable {I γ : Type} [Enc I] [Enc γ] {K : StringOracle} (short : K.Short W)
include short

open Classical in
theorem prob_le {A : BitVec m' → Prop} {B : BitSequence → Prop}
    (imp : ∀ C : Prog.Store, A (C.result m') → B (spellOut (C.result m))) :
    (K.onWords W).law.prob P ps T input (A ·.out) ≤ ((M.law τ x K).map (·.1)).toOuterMeasure {o | ∃ s ∈ o, B s} := by
  refine (h.mean_le short.serves short.run_askString (f := fun r _ => if A r then 1 else 0)
    (g := fun s _ => if B s then 1 else 0) fun C _ => ?_).trans_eq ?_
  · split
    exacts [ge_of_eq (ite_eq_left (imp C ‹_›)), zero_le]
  · rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    exact tsum_congr fun ⟨o, _⟩ => by cases o <;> simp [law, spellLog, Set.indicator]

/-- The machine writes the string of `y` at least as often as the program says `y`. -/
theorem le_says (y : γ) :
    (K.onWords W).law.prob (m := m) P ps T input (Says ·.out y) ≤ (M.law τ x K).map (·.1) (some (bitsOf y)) :=
  (h.prob_le short (A := (Says · y)) (B := (· = bitsOf y)) fun _ => spellOut_eq.2).trans_eq
    ((congrArg _ (Set.ext (by simp))).trans (PMF.toOuterMeasure_apply_singleton ..))

/-- … and as often, if the program halts with probability one. -/
theorem prob_says (sure : (K.onWords W).law.prob (m := m') P ps T input ⊤ = 1) (y : γ) :
    (K.onWords W).law.prob (m := m) P ps T input (Says ·.out y) = (M.law τ x K).map (·.1) (some (bitsOf y)) := by
  refine (h.le_says short y).antisymm (le_of_compl (one_le_prob_add sure (Says · y))
    (h.prob_le short (A := (¬Says · y)) (B := (· ≠ bitsOf y)) fun _ => mt spellOut_eq.1) ?_)
  generalize (M.law τ x K).map (·.1) = ν
  rw [← ν.toOuterMeasure_apply_singleton, ν.toOuterMeasure_apply, ν.toOuterMeasure_apply, ← ENNReal.tsum_add]
  refine (ENNReal.tsum_le_tsum fun o => ?_).trans_eq ν.tsum_coe
  by_cases same : o = some (bitsOf y)
  exacts [by simp [same], by simpa [same] using Set.indicator_le_self ..]

/-- Then the machine halts with probability one. -/
theorem halts (sure : (K.onWords W).law.prob (m := m') P ps T input ⊤ = 1) : (M.law τ x K).map (·.1) none = 0 := by
  by_contra possible
  obtain ⟨z, hz, running⟩ := (PMF.mem_support_map_iff ..).1 possible
  obtain ⟨_, halted, -⟩ := h.surely short.serves short.run_askString (A := ⊤) (B := ⊤) (fun _ _ => id) sure
    (fun _ => id) z hz
  cases running.symm.trans halted

/-- If the queries of the program lie in `E` with probability one, so do those of the machine. -/
theorem asked {E : List I → Prop} {A : RunOutcome (oracleAndCoin W) m' → Prop}
    (sure : (K.onWords W).law.prob P ps T input A = 1) (event : ∀ r, A r → QueriesIn E r.side.base.log) :
    ∀ z ∈ (M.law τ x K).support, ∃ l, z.2.map (·.1) = l.map bitsOf ∧ E l := by
  have spelt {log : Log W} : QueriesIn E log → ∃ l, (spellLog log).map (·.1) = l.map bitsOf ∧ E l := by
    rintro ⟨l, queries, mem⟩
    refine ⟨l, ?_, mem⟩
    clear mem sure event
    induction queries with
    | nil => rfl
    | cons query _ ih => exact congrArg₂ _ (spell_eq (query.2 ▸ holds_word query.1)) ih
  intro z hz
  let good (s : List (BitSequence × BitSequence)) := ∃ l, s.map (·.1) = l.map bitsOf ∧ E l
  obtain ⟨_, -, asked⟩ := h.surely short.serves short.run_askString (A := fun _ => good) (B := fun _ => good)
    (fun _ _ => id) sure (fun r => spelt ∘ event r) z hz
  exact asked

end OracleTuring.Mimics

end

/-! ## Queries that do not depend on the answers -/

section
variable {W : ℕ} {α : Type} {t : Comp (oracleAndCoin W).qsig α} {x : Transcript (oracleAndCoin W)} {κ : AnswerLaw W}

/-- The oracle that gives every answer. -/
noncomputable abbrev anyAnswer (W : ℕ) : AnswerLaw W := fun _ _ => .uniformOfFintype _

/-- The first `n` words that the coin takes from the tape `r`, the latest first. -/
def tossed : ℕ → BitSequence → List Word
  | 0, _ => []
  | n + 1, r => tossed n (r.drop 64) ++ [word 64 (r.takeD 64 false)]

theorem tossed_suffix {n n' : ℕ} (le : n ≤ n') (r : BitSequence) : tossed n r <:+ tossed n' r := by
  induction n generalizing n' r with
  | zero => exact List.nil_suffix
  | succ n ih =>
    obtain _ | n' := n'
    · omega
    obtain ⟨later, same⟩ := ih (Nat.le_of_succ_le_succ le) (r.drop 64)
    exact ⟨later, by rw [tossed, tossed, ← same, List.append_assoc]⟩

/-- The coin reads the next bits of the tape. -/
theorem tape_flipBits {S : Interface} {β : Type} (n : ℕ) (k : BitVec n → Process S β) (r : BitSequence) :
    ((flipBits n).bind k).tape r = (k (word n (r.takeD n false))).tape (r.drop n) := by
  have bits (n : ℕ) (k : List Bool → Process S β) (r : BitSequence) :
      (Process.bind ((unary n).mapM fun _ => Process.lift fair) k).tape r = (k (r.takeD n false)).tape (r.drop n) := by
    induction n generalizing k r with
    | zero => rfl
    | succ n ih =>
      have first : ((unary (n + 1)).mapM fun _ => (Process.lift fair : Process S Bool)) =
          .draw fair fun b => Process.bind ((unary n).mapM fun _ => Process.lift fair) fun l => .ret (b :: l) :=
        List.mapM_cons ..
      rw [first, Process.draw_bind, Process.tape_bool, Process.bind_assoc', ih]
      cases r <;> simp
  rw [flipBits, Process.bind_assoc', bits]
  rfl

/-- A run of the party on the tape `r` is a run of the program whose coin returns the words of `r` in turn. -/
theorem exists_run_of_tape {K : StringOracle} (short : K.Short W) {β : Type} {F : α → Option β} {r : BitSequence} {z}
    (hz : z ∈ (((ending (withCoin askString) t F).tape r).run K.logging (spellLog x.base.log)).support) :
    ∃ z₀ ∈ (Tape.lawOf (anyAnswer W).law t x).support, z.2 = spellLog z₀.2.base.log ∧
      ∃ n, coinsIn z₀.2 = tossed n r ++ coinsIn x := by
  induction t generalizing r x with
  | done => exact ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, PMF.eq_of_mem_support_pure hz ▸ rfl, 0, rfl⟩
  | ask e q k ih =>
    cases e
    case call o =>
      rw [ending, toProc, Process.bind_assoc'] at hz
      obtain _ | _ | ⟨⟨⟩⟩ := o
      · obtain ⟨z₀, possible, asked, n, coins⟩ := ih _ (x := ⟨none, q, word 64 (r.takeD 64 false)⟩ :: x)
          (tape_flipBits 64 _ r ▸ hz)
        exact ⟨z₀, (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, possible⟩, asked, n + 1,
          coins.trans (by rw [tossed, List.append_assoc]; rfl)⟩
      · obtain ⟨_, answered, rest⟩ := (PMF.mem_support_bind_iff ..).1 hz
        obtain ⟨a, given, rfl⟩ := (PMF.mem_support_map_iff ..).1 answered
        have logged : (spell q, a) :: spellLog x.base.log = spellLog ((q, pad W a) :: x.base.log) := by
          simp [spellLog, unpad_pad (short _ _ a given).1 (short _ _ a given).2]
        obtain ⟨z₀, possible, asked, coins⟩ := ih _ (x := ⟨some none, q, pad W a⟩ :: x) (r := r) (logged ▸ rest)
        exact ⟨z₀, (PMF.mem_support_bind_iff ..).2 ⟨_, PMF.mem_support_uniformOfFintype _, possible⟩, asked, coins⟩
    all_goals exact ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, PMF.eq_of_mem_support_pure hz ▸ rfl, 0, rfl⟩

variable {P : Prog Machine.Names Empty} {ps : List ℕ} {input : List Word} {T : ℕ}

open Classical in
/-- What is possible is a branch of the program. -/
theorem exists_run_of_lawOf (halts : HaltsWith (oracleAndCoin W) P ps T input) {z}
    (h : z ∈ (Tape.lawOf κ.law (P.tree (Machine.askSig W) 0 0 (.start ps input) T) []).support) :
    ∃ O, ∃ r ∈ runsWith P ps T input O W, r.weight ≠ 0 ∧ r.side = z.2 := by
  by_contra! none
  have never : (κ.law.mean (m := W) P ps T input fun r => if r.side = z.2 then 1 else 0) = 0 := by
    refine (ite_eq_left halts.1).trans (ENNReal.tsum_eq_zero.2 fun y => mul_eq_zero_of_right _ ?_)
    refine ENNReal.iSup_eq_zero.2 fun O => List.sum_eq_zero (List.forall_mem_map.2 fun r hr => ?_)
    by_cases weight : r.weight = 0
    exacts [by simp [weight], by simp [none O r hr weight]]
  rw [Tape.mean_output halts.1 halts.timely fun _ y => if y = z.2 then 1 else 0, Prog.output, Tape.worth_map,
    Tape.worth_eq_lawOf (Prog.Classical.tree halts.1 T), ENNReal.tsum_eq_zero] at never
  obtain ⟨_ | l, y⟩ := z
  · exact h (Tape.lawOf_none (Tape.haltsWith_iff.1 halts).2.total (Prog.Classical.tree halts.1 T))
  · exact h (by simpa using never (some l, y))

/-- The machine for a program that halts in time and has non-adaptive queries asks non-adaptively. -/
theorem OracleTuring.Mimics.nonAdaptive {α : Type} [Enc α] {P : PolyOracleProgram} {u : ℕ} {x : α} {k c m τ : ℕ}
    {Q : Type} {M : OracleTuring k Q} {s : BitSequence}
    (h : M.Mimics P.prog [(wordsOf x).length, u] (wordsOf x) c (P.wide u x) m
      (P.time (wordsOf x).length u) τ s) (halts : P.Halts u x) (blind : P.NonAdaptive u x) :
    M.NonAdaptive τ s (P.wide u x) := by
  replace halts := halts _ _ (gives_wordsOf x)
  obtain ⟨P', ⟨silent, -⟩, blind⟩ := blind _ _ (gives_wordsOf x)
  let t := P.prog.tree (Machine.askSig (P.wide u x)) 0 0 (.start [(wordsOf x).length, u] (wordsOf x))
    (P.time (wordsOf x).length u)
  have occurs {z} (hz : z ∈ (Tape.lawOf (anyAnswer _).law t []).support) : ∃ O r es,
      Occurs (oracleAndCoin (P.wide u x)) ⊤ [(wordsOf x).length, u] (wordsOf x) P' O (m := P.wide u x) r es ∧
        coinWords es = (coinsIn z.2).reverse ∧ queryWords es = (queriesIn z.2).reverse := by
    obtain ⟨O, r, run, weight, side⟩ := exists_run_of_lawOf halts hz
    obtain ⟨es, occurs, calls⟩ := Machine.occurs_of_mem_runsWith (fair := ⊤) (silent ▸ run) weight fun _ _ => trivial
    exact ⟨O, _, es, occurs, side ▸ words_eq_of_exchanges calls⟩
  have earlier {z z'} (hz : z ∈ (Tape.lawOf (anyAnswer _).law t []).support)
      (hz' : z' ∈ (Tape.lawOf (anyAnswer _).law t []).support) (coins : coinsIn z.2 <:+ coinsIn z'.2) :
      queriesIn z.2 = queriesIn z'.2 := by
    obtain ⟨O, r, es, run, drawn, asked⟩ := occurs hz
    obtain ⟨O', r', es', run', drawn', asked'⟩ := occurs hz'
    rw [← List.reverse_inj, ← asked, ← asked']
    exact blind _ _ _ _ _ _ run run' (drawn ▸ drawn' ▸ List.reverse_prefix.2 coins)
  have program r (K : StringOracle) (short : K.Short (P.wide u x))
      (z : Option BitSequence × List (BitSequence × BitSequence))
      (hz : z ∈ ((M.onTape τ s r).run K.logging []).support) : ∃ z₀ ∈ (Tape.lawOf (anyAnswer _).law t []).support,
        z.2.map (·.1) = (queriesIn z₀.2).map spell ∧ ∃ n, coinsIn z₀.2 = tossed n r := by
    have never := not_out_ending_tape (ans := Brief c (P.wide u x)) (h := withCoin askString)
      (F := fun l => if l.2.steps ≤ P.time (wordsOf x).length u then some (spellOut (l.1.result m)) else none)
      (Prog.Classical.tree halts.1 _)
      ((Tape.haltsWith_iff.1 halts).2.mono fun _ _ _ => by rw [ite_eq_left (by omega)]; nofun) r
    rw [PMF.eq_of_tv_le_zero (((h.onTape r).near never).tv_le _ _ _
      (((short.serves (c := c)).mono fun _ _ => trivial).within trivial))] at hz
    obtain ⟨z₀, possible, asked, n, coins⟩ := exists_run_of_tape (x := []) short hz
    exact ⟨z₀, possible, by simp [asked, spellLog], n, coins.trans (List.append_nil _)⟩
  intro r K K' short short' z hz z' hz'
  obtain ⟨y, hy, asked, n, coins⟩ := program r K short z hz
  obtain ⟨y', hy', asked', n', coins'⟩ := program r K' short' z' hz'
  rw [asked, asked']
  obtain le | le := le_total n n'
  · rw [earlier hy hy' (coins ▸ coins' ▸ tossed_suffix le r)]
  · rw [earlier hy' hy (coins ▸ coins' ▸ tossed_suffix le r)]

end

theorem poly_spellOut {Γ : Ctx} {m : Γ.ι → ℕ} {r : ∀ i, BitVec (m i)} (hm : PolyU Γ m) (hr : Poly Γ r) :
    Poly Γ fun i => spellOut (r i) := (poly_said .val hm hr).option_elim .nil (.val_prefixCode .var)

theorem runs_askString {Γ : Ctx} {W : Γ.ι → ℕ} (c : ℕ) (wide : PolyU Γ W) :
    Cryptography.Runs (Γ.ext (fun i => BitVec (W i)) fun _ _ => True) (fun p => Brief c (W p.1)) fun p =>
      askString p.2.1 := by
  let Δ := Γ.ext (fun i => BitVec (W i)) fun _ _ => True
  have query : Poly Δ fun p => spell p.2.1 := .val_prefixCode (poly_bitList wide.weaken .var).val_parse
  have width : PolyU (Δ.ext (fun _ => BitSequence) fun _ _ => True) fun p => W p.1.1 := wide.weaken.weaken
  have word : Poly (Δ.ext (fun _ => BitSequence) fun _ _ => True) fun p => pad (W p.1.1) p.2.1 :=
    .ite' (Poly.var.eq .nil) (poly_writeAns (γ := fun _ => BinaryTree) (o := fun _ => none) width .none)
      (poly_word width .var)
  have short : Small Δ (fun _ => BitSequence) fun p => Brief c (W p.1) (spell p.2.1) :=
    (Small.bool.list ((((PBd.length query).add (.const 2)).pow c).add wide.bd.weaken)).mono
      fun _ _ le => ⟨le, fun _ _ => trivial⟩
  exact (Cryptography.Runs.query (S := fun _ => functionInterface BitSequence BitSequence) query short).bind
    (fun _ _ _ => trivial) (.ret word)
    fun _ _ _ => rfl

/-- A situation, a time, and a number of bits of the output: the one that is computed, or else one that is large
enough. -/
structure Occasion {ι : Type} (input : ι → List Word) (bits : ι → Option ℕ) : Type where
  i : ι
  (T m : ℕ)
  enough : (bits i).elim (128 * (T + (input i).length) + 2 ≤ m) (· = m)

/-- One machine serves all occasions, if what the program is told and given is computed from `x i`. -/
theorem exists_mimics (P : Prog Machine.Names Empty) (c : ℕ) {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i}
    {ps : ι → List ℕ} {input : ι → List Word} {W : ι → ℕ} {bits : ι → Option ℕ} (told : Poly (.given x) ps)
    (given : Poly (.given x) input) (hW : Poly (.given x) W) (hb : Poly (.given x) bits) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (d : ℕ), ∀ i T m τ,
      (bits i).elim (128 * (T + (input i).length) + 2 ≤ m) (· = m) →
      (bitSize (x i) + ((ps i).sum + W i + (bits i).getD 0 + T) + 2) ^ d ≤ τ →
        M.Mimics P (ps i) (input i) c (W i) m T τ (bitsOf (x i)) := by
  let κ := Occasion input bits
  let n (p : κ) := (ps p.i).sum + W p.i + (bits p.i).getD 0 + p.T
  let Γ := (Ctx.given fun p : κ => bitsOf (x p.i)).allow n
  have string : Poly Γ fun p => bitsOf (x p.i) := PolyT.allow Poly.given n
  have object : Γ.Le (.given x) (·.i) := Poly.le_given (string.val_parse.of_enc fun i => BinaryTree.parse_prefixCode _)
  have bound {b : κ → ℕ} (le : ∀ p, b p ≤ n p := by intro; simp only [n]; omega) : PBd Γ b :=
    (PBd.allowed (.given fun p : κ => bitsOf (x p.i)) n).of_le le
  have wide : PolyU Γ fun p => W p.i := .of_bd (hW.le object) bound
  have sum : PBd Γ fun p => (ps p.i).sum := bound
  have time : PBd Γ fun p => p.T := bound
  let Δ := Γ.ext (fun _ => Memory) ⊤
  have filled : PolyU Δ fun q => 128 * q.2.1.mem.length := Memory.polyU_cells .var
  have long : PolyU Δ fun q => (bits q.1.i).getD (128 * q.2.1.mem.length) :=
    .of_bd ((hb.le object).weaken.option_getD filled.toPoly)
      (((bound (b := fun p => (bits p.i).getD 0)).weaken.add filled.bd).of_le fun q => by cases bits q.1.i <;> simp)
  have shown : Poly Δ fun q => reader (bits q.1.i) q.2.1 :=
    poly_spellOut long (poly_readBits .var (Memory.areg.poly .var (.const 0)) long)
  have pursued : Pursues Γ (fun p => Brief c (W p.i)) fun p => ending (withCoin askString)
      (P.tree (Machine.askSig (W p.i)) 0 0 (.start (ps p.i) (input p.i)) p.T) fun l =>
        if l.2.steps ≤ p.T then some (spellOut (l.1.result p.m)) else none := by
    refine pursues_ending (ans := fun p : κ => Brief c (W p.i)) (read := fun p : κ => reader (bits p.i))
      (name := askName) P askNumber (by rintro (_ | _ | ⟨⟨⟩⟩) <;> rfl) (told.le object) sum (given.le object)
      (wide.bd.add (.const 64)) time (by rintro _ (_ | _ | ⟨⟨⟩⟩) <;> simp [wordBits])
      (answered_withCoin (f := fun _ => askString) wide (runs_askString c wide))
        (fun _ _ => ⟨([] : BitSequence), zero_le⟩)
      shown fun p _ l _ path value => ?_
    obtain ⟨timely, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 value
    obtain ⟨A, cells, few⟩ := Prog.exists_cells path
    refine ⟨timely, fun C store => (reader_eq (store.m ▸ cells) (by omega) p.enough).trans ?_⟩
    rw [Prog.Store.result, store.a, store.m]
  obtain ⟨k, Q, finite, M, d, outlasts⟩ := pursued.exists_oracleTuring wide.bd fun _ _ _ => id
  exact ⟨k, Q, finite, M, d, fun i T m τ enough late =>
    ⟨(outlasts ⟨i, T, m, enough⟩ τ late).1, (outlasts ⟨i, T, m, enough⟩ τ late).2⟩⟩

/-! ## Any program -/

section
variable (P : Prog (Adjoin (Adjoin Empty)) Empty) {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] {x : ∀ i, α i}
  {ps : ι → List ℕ} {input : ι → List Word} {W : ι → ℕ}

/-- ANY program with coin and oracle, if what it is told and given and the width of the queries are computed from `x i`:
the runs that say an output within `T` steps are runs of an oracle machine within a time polynomial in `T`, `|x i|` and
these numbers. The machine is told neither `T` nor the number `m` of bits in which the output is read. -/
public theorem exists_turing_mean_le (told : FP x ps) (given : FP x input) (wide : FP x W) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (d : ℕ),
    ∀ i T, ∀ τ ≥ (bitSize (x i) + ((ps i).sum + W i + T) + 2) ^ d, ∀ K : StringOracle, K.Short (W i) →
      ∀ (m : ℕ) (g : BitSequence → List (BitSequence × BitSequence) → ℝ≥0∞), (∀ l, g [] l = 0) →
        (K.onWords (W i)).law.mean (m := m) P (ps i) T (input i)
          (fun r => g (spellOut r.out) (spellLog r.side.base.log)) ≤
        ∑' z, M.law τ (bitsOf (x i)) K z * z.1.elim 0 (g · z.2) := by
  obtain ⟨k, Q, finite, M, d, mimics⟩ := exists_mimics P 0 told.poly given.poly wide.poly .none
  refine ⟨k, Q, finite, M, d, fun i T τ late K short m g idle => ?_⟩
  refine (mimics i T _ τ (le_max_left _ m) late).mean_le short.serves short.run_askString
    (f := fun r => g (spellOut r)) fun C l => ?_
  obtain silent | same := spellOut_result C (le_max_right (128 * (T + (input i).length) + 2) m)
  exacts [(silent ▸ idle l).trans_le zero_le, same ▸ le_rfl]

/-- A Las Vegas program with `N` steps on average and no wrong output: within a time polynomial in `T` the machine
writes a `good` output, except with probability `N / (T + 1)`. The mean of its time is not bounded here. -/
public theorem exists_turing_vegas (told : FP x ps) (given : FP x input) (wide : FP x W) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (d : ℕ),
    ∀ i {γ : Type} [Enc γ] (good : γ → Prop) (N m : ℕ) (K : StringOracle), K.Short (W i) →
      (K.onWords (W i)).law.LasVegas P (ps i) (input i) N →
      (∀ T, ((K.onWords (W i)).law.prob P (ps i) T (input i) fun r : RunOutcome _ m =>
        ¬∃ y, good y ∧ Says r.out y) = 0) → ∀ T, ∀ τ ≥ (bitSize (x i) + ((ps i).sum + W i + T) + 2) ^ d,
        1 ≤ (M.law τ (bitsOf (x i)) K).toOuterMeasure {z | ∃ y, good y ∧ z.1 = some (bitsOf y)} + N / (T + 1) := by
  obtain ⟨k, Q, finite, M, d, mimics⟩ := exists_mimics P 0 told.poly given.poly wide.poly .none
  refine ⟨k, Q, finite, M, d, fun i _ _ good N m K short vegas sure T τ late => ?_⟩
  have timely := (vegas.one_le T m).2
  have right := mean_one_le (κ := K.onWords (W i)) (P := P) (ps := ps i) (input := input i) (T := T)
    fun r : BitVec m => ∃ y, good y ∧ Says r y
  rw [sure T, add_zero] at right
  have written := (mimics i T _ τ (le_max_left _ m) late).prob_le short (A := fun r => ∃ y, good y ∧ Says r y)
    (B := fun s => ∃ y, good y ∧ s = bitsOf y) fun C ⟨y, hy, spelt⟩ =>
      ⟨y, hy, spellOut_eq.2 (says_result (le_max_right ..) spelt)⟩
  rw [PMF.toOuterMeasure_map_apply] at written
  refine timely.trans (add_le_add (right.trans (written.trans (MeasureTheory.measure_mono ?_))) le_rfl)
  rintro _ ⟨_, halted, y, hy, rfl⟩
  exact ⟨y, hy, halted⟩

end

/-! ## The formats of the statements -/

section
variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]

theorem Common.PolyOracleProgram.exists_mimics (P : PolyOracleProgram) (c : ℕ) {u : ι → ℕ} {x : ∀ i, α i} {z : ∀ i, β i}
    (hu : PolyU (.given z) u) (hx : Poly (.given z) x) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (d : ℕ),
    ∀ i, ∀ τ ≥ (bitSize (z i) + 2) ^ d, M.Mimics P.prog [(wordsOf (x i)).length, u i] (wordsOf (x i)) c
      (P.wide (u i) (x i)) (P.wide (u i) (x i)) (P.time (wordsOf (x i)).length (u i)) τ (bitsOf (z i)) := by
  have wide := P.poly_wide hu hx
  obtain ⟨k, Q, finite, M, d, mimics⟩ := QL.exists_mimics P.prog c (hx.wordsOf.list_length.cons (hu.toPoly.cons .nil))
    hx.wordsOf wide.toPoly wide.toPoly.some
  obtain ⟨e, time⟩ := ((((Poly.given (x := z)).bitsOf.un_length.bd.add ((((pbd_told hu hx).add wide.bd).add wide.bd).add
    (P.polyU_time hu hx).bd)).add (.const 2)).pow d).exists_le
  exact ⟨k, Q, finite, M, e, fun i τ late => mimics i _ _ τ rfl ((time i).trans
    ((Nat.pow_le_pow_left (Nat.add_le_add_right (leafCount_le_length_bitsOf _) 2) e).trans late))⟩

/-- The machine is given `x i` alone and computes `u i`. -/
private theorem Common.PolyOracleProgram.exists_mimics_untold (P : PolyOracleProgram) {u : ι → ℕ} {x : ∀ i, α i}
    (told : FP x u) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (c : ℕ), ∀ i (τ : ℕ),
      (u i + bitSize (x i) + 2 : ℝ) ^ c ≤ τ → M.Mimics P.prog [(wordsOf (x i)).length, u i] (wordsOf (x i)) 0
        (P.wide (u i) (x i)) (P.wide (u i) (x i)) (P.time (wordsOf (x i)).length (u i)) τ (bitsOf (x i)) := by
  have hx := Poly.given (x := x)
  have words := hx.wordsOf.list_length
  have wide : Poly (.given x) fun i => P.wide (u i) (x i) :=
    (Poly.const 64).nat_mul (((words.nat_add told.poly).nat_add (.const 2)).nat_pow (.un_const P.widthExponent))
  obtain ⟨k, Q, finite, M, d, mimics⟩ :=
    QL.exists_mimics P.prog 0 (words.cons (told.poly.cons .nil)) hx.wordsOf wide wide.some
  let Γ := (Ctx.given x).allow u
  have input : Poly Γ x := PolyT.allow hx u
  have number : PolyU Γ u := .of_bd (PolyT.allow told.poly u) (PBd.allowed (.given x) u)
  have width := (P.poly_wide number input).bd
  obtain ⟨c, time⟩ := (((input.bitsOf.un_length.bd.add ((((pbd_told number input).add width).add width).add
    (P.polyU_time number input).bd)).add (.const 2)).pow d).exists_le
  refine ⟨k, Q, finite, M, c, fun i τ late => ?_⟩
  have size : Γ.sz i + 2 ≤ u i + bitSize (x i) + 2 := by
    have : leafCount (x i) ≤ bitSize (x i) := leafCount_le_length_bitsOf (x i)
    change leafCount (x i) + u i + 2 ≤ _
    omega
  exact mimics i _ _ τ rfl ((time i).trans ((Nat.pow_le_pow_left size c).trans (mod_cast late)))

/-- A machine that mimics the program runs and asks as the program does. -/
private theorem Common.PolyOracleProgram.Runs.mimicked {α I γ Q : Type} {O : I → Type} [Enc α] [Enc I]
    [∀ q, Enc (O q)] [Enc γ] {P : PolyOracleProgram} {u k τ : ℕ} {x : α} {L : OracleClass I O} {ok n}
    {Φ : PMF (Option γ) → Prop} {M : OracleTuring k Q} {z : BitSequence} (runs : P.Runs u x L ok n Φ)
    (mimics : M.Mimics P.prog [(wordsOf x).length, u] (wordsOf x) 0 (P.wide u x)
      (P.wide u x) (P.time (wordsOf x).length u) τ z) :
    M.Runs τ z (P.wide u x) L Φ ∧ M.Asks τ z (P.wide u x) L fun l => l.length ≤ n ∧ ∀ y ∈ l, ok y := by
  have sure (K : StringOracle) (obeys : K.Obeys _ L) := runs.calls _ _ (gives_wordsOf _) _ obeys.onWords
  refine ⟨⟨mimics.ends (runs.halts _ _ (gives_wordsOf _)), fun K obeys => ?_⟩, fun K obeys =>
    mimics.asked obeys.short (sure K obeys) fun _ => id⟩
  obtain ⟨μ, good, law⟩ := runs.output _ _ (gives_wordsOf _) _ obeys.onWords
  exact ⟨μ, good, fun y => (mimics.prob_says obeys.short
    (Tape.prob_eq_one_of_imp (sure K obeys) fun _ _ => trivial) y).symm.trans (law y)⟩

/-- A program in the format `PolyOracleProgram` is an oracle machine that is given `(1^u, x)`: it halts in polynomial
time, and what `PolyOracleProgram.Runs` says of the queries and of the law of the output of the program holds for the
machine. -/
public theorem Common.PolyOracleProgram.exists_turing (P : PolyOracleProgram) (u : ι → ℕ) (x : ∀ i, α i) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (d : ℕ),
    ∀ i {I γ : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] [Enc γ] (L : OracleClass I O) ok n
      (Φ : PMF (Option γ) → Prop), P.Runs (u i) (x i) L ok n Φ → ∀ τ ≥ (bitSize (UnaryNumber.mk (u i), x i) + 2) ^ d,
        M.Runs τ (bitsOf (UnaryNumber.mk (u i), x i)) (P.wide (u i) (x i)) L Φ ∧
          M.Asks τ (bitsOf (UnaryNumber.mk (u i), x i)) (P.wide (u i) (x i)) L fun l => l.length ≤ n ∧ ∀ y ∈ l,
            ok y := by
  have input := Poly.given (x := fun i => (UnaryNumber.mk (u i), x i))
  obtain ⟨k, Q, finite, M, d, mimics⟩ := P.exists_mimics 0 (u := u) input.fst input.snd
  exact ⟨k, Q, finite, M, d, fun i _ _ _ _ _ _ L ok n Φ runs τ late => runs.mimicked (mimics i τ late)⟩

/-- The same for a machine that is given `x i` alone, if `u i` is computed from `x i`. -/
public theorem Common.PolyOracleProgram.exists_turing_untold (P : PolyOracleProgram) {u : ι → ℕ} {x : ∀ i, α i}
    (told : FP x u) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (c : ℕ),
    ∀ i {I γ : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] [Enc γ] (L : OracleClass I O) ok n
      (Φ : PMF (Option γ) → Prop), P.Runs (u i) (x i) L ok n Φ → ∀ τ : ℕ, (u i + bitSize (x i) + 2 : ℝ) ^ c ≤ τ →
        M.Runs τ (bitsOf (x i)) (P.wide (u i) (x i)) L Φ ∧
          M.Asks τ (bitsOf (x i)) (P.wide (u i) (x i)) L fun l => l.length ≤ n ∧ ∀ y ∈ l, ok y :=
  have ⟨k, Q, finite, M, c, mimics⟩ := P.exists_mimics_untold told
  ⟨k, Q, finite, M, c, fun i _ _ _ _ _ _ _ _ _ _ runs τ late => runs.mimicked (mimics i τ late)⟩

/-- PAPER. P04 Section 1.4: every program in the format `PolyOracleProgram` is a probabilistic oracle Turing machine. -/
public theorem Common.PolyOracleProgram.exists_simulates (P : PolyOracleProgram) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (c : ℕ), M.Simulates c P := by
  obtain ⟨k, Q, finite, M, c, runs⟩ := P.exists_turing Prod.fst fun i : ℕ × BinaryTree => i.2
  exact ⟨k, Q, finite, M, c, fun u x L ok n Φ h => runs (u, enc x) L ok n Φ ⟨h.halts, h.total, h.calls, h.output⟩⟩

public theorem OracleTuring.Runs.imp {k : ℕ} {Q I γ : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] [Enc γ]
    {M : OracleTuring k Q} {τ W : ℕ} {x : BitSequence} {L : OracleClass I O} {Φ Ψ : PMF (Option γ) → Prop}
    (h : M.Runs τ x W L Φ) (imp : ∀ μ, Φ μ → Ψ μ) : M.Runs τ x W L Ψ :=
  ⟨h.halts, fun K obeys => (h.output K obeys).imp fun μ law => law.imp_left (imp μ)⟩

/-- Tests need no more than three bits for their answers. -/
public theorem OracleTuring.Runs.narrow {k : ℕ} {Q I γ : Type} [Enc I] [Enc γ] {M : OracleTuring k Q} {τ W : ℕ}
    {x : BitSequence} {L : OracleClass I fun _ => Bool} {Φ : PMF (Option γ) → Prop} (h : M.Runs τ x W L Φ)
    (wide : 3 ≤ W) :
    M.Runs τ x 3 L Φ := by
  refine ⟨fun out => h.halts (out.mono fun _ _ short => short.trans wide), fun K obeys => ?_⟩
  refine h.output K ⟨obeys.short.mono wide, fun l q => ?_⟩
  obtain ⟨μ, mem, law⟩ := obeys.law l q
  exact ⟨μ, mem, fun y _ => law y (by cases y <;> decide)⟩

/-- A program whose oracle is a test is an oracle machine that is given `x i` alone, if the number `u i` that the
program is told is computed from `x i`. If the program halts in time with all oracles, the machine does so with all
tests, and its queries are non-adaptive if those of the program are. -/
public theorem Common.PolyOracleProgram.exists_tests (P : PolyOracleProgram) {u : ι → ℕ} {x : ∀ i, α i}
    (told : FP x u) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (c : ℕ), ∀ i,
      (∀ {I γ : Type} [Enc I] [Enc γ] (𝒪 : RandomFunction I fun _ => Bool) (Φ : PMF (Option γ) → Prop),
        P.Runs (u i) (x i) 𝒪.spec ⊤ ⊤ Φ → M.Tests c (u i) (x i) 𝒪 Φ) ∧
      (P.Halts (u i) (x i) → P.NonAdaptive (u i) (x i) →
        ∀ τ : ℕ, (u i + bitSize (x i) + 2 : ℝ) ^ c ≤ τ → M.NonAdaptive τ (bitsOf (x i)) OracleTuring.testBits) ∧
      (P.Halts (u i) (x i) → ∀ τ : ℕ, (u i + bitSize (x i) + 2 : ℝ) ^ c ≤ τ →
        ¬(M.party τ (bitsOf (x i))).CanReturn (fun _ (a : BitSequence) => a.length ≤ OracleTuring.testBits) none) := by
  obtain ⟨k, Q, finite, M, c, mimics⟩ := P.exists_mimics_untold told
  refine ⟨k, Q, finite, M, c, fun i => ?_⟩
  replace mimics := mimics i
  have three : 3 ≤ P.wide (u i) (x i) := le_mul_of_le_of_one_le (by decide) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  exact ⟨fun 𝒪 Φ runs τ late => (runs.mimicked (mimics τ late)).1.narrow three,
    fun halts blind τ late r K K' short short' =>
      (mimics τ late).nonAdaptive halts blind r K K' (short.mono three) (short'.mono three),
    fun halts τ late out => (mimics τ late).ends (halts _ _ (gives_wordsOf _))
      (out.mono fun _ _ short => short.trans three)⟩

/-- The same for a program that need not halt in time with other oracles than those of `L`. The machine writes each
output at least as often as the program. If the program halts in time with probability one (which `Asks` includes), so
does the machine, with the same queries and the same law. -/
public theorem Common.PolyOracleProgram.exists_turing_on (P : PolyOracleProgram) (u : ι → ℕ) (x : ∀ i, α i) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (d : ℕ),
    ∀ i {I γ : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] [Enc γ] (L : OracleClass I O) (Φ : PMF (Option γ) → Prop),
      P.Outputs (u i) (x i) (Obeys · L) Φ → ∀ τ ≥ (bitSize (UnaryNumber.mk (u i), x i) + 2) ^ d,
        M.Attains τ (bitsOf (UnaryNumber.mk (u i), x i)) (P.wide (u i) (x i)) L Φ ∧ ∀ E, P.Asks (u i) (x i) L E →
          M.RunsOn τ (bitsOf (UnaryNumber.mk (u i), x i)) (P.wide (u i) (x i)) L Φ ∧
            M.Asks τ (bitsOf (UnaryNumber.mk (u i), x i)) (P.wide (u i) (x i)) L E := by
  have input := Poly.given (x := fun i => (UnaryNumber.mk (u i), x i))
  obtain ⟨k, Q, finite, M, d, mimics⟩ := P.exists_mimics 0 (u := u) input.fst input.snd
  refine ⟨k, Q, finite, M, d, fun i _ _ _ _ _ _ L Φ outputs τ late => ⟨fun K obeys => ?_, fun E asks =>
    ⟨fun K obeys => ?_, fun K obeys => (mimics i τ late).asked obeys.short
      (asks _ _ (gives_wordsOf _) _ obeys.onWords) fun _ => id⟩⟩⟩
  all_goals obtain ⟨μ, good, law⟩ := outputs _ _ (gives_wordsOf _) _ obeys.onWords
  · exact ⟨μ, good, fun y => (law y).ge.trans ((mimics i τ late).le_says obeys.short y)⟩
  · have sure := Tape.prob_eq_one_of_imp (B := ⊤) (asks _ _ (gives_wordsOf _) _ obeys.onWords) fun _ _ => trivial
    exact ⟨(mimics i τ late).halts obeys.short sure, μ, good,
      fun y => ((mimics i τ late).prob_says obeys.short sure y).symm.trans (law y)⟩

variable (P : BitwiseOracleProgram) {x : ∀ i, α i} {w : ι → ℕ} (told : FP x w)

include told in
/-- The output is read from `w i` words. -/
theorem Common.BitwiseOracleProgram.exists_mimics : ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (d : ℕ),
    ∀ i T, ∀ τ ≥ (bitSize (x i) + w i + T + 2) ^ d,
      M.Mimics P.prog [(wordsOf (x i)).length] (wordsOf (x i)) 0 (64 * w i) (64 * w i) T τ (bitsOf (x i)) := by
  have hx := Poly.given (x := x)
  have wide := (Poly.const 64).nat_mul told.poly
  obtain ⟨k, Q, finite, M, d, mimics⟩ := QL.exists_mimics P.prog 0 (hx.wordsOf.list_length.cons .nil) hx.wordsOf wide
    wide.some
  refine ⟨k, Q, finite, M, 9 * d, fun i T τ late => mimics i T _ τ rfl
    (((Nat.pow_le_pow_left ?_ d).trans_eq (pow_mul ..).symm).trans late)⟩
  have words := length_wordsOf_le_bitSize (x i)
  calc _ ≤ 2 ^ 8 * (bitSize (x i) + w i + T + 2) := by simp; omega
    _ ≤ (bitSize (x i) + w i + T + 2) ^ 8 * (bitSize (x i) + w i + T + 2) := by gcongr; omega

/-- A program in the format `BitwiseOracleProgram` is an oracle machine that is given `x i`, if the number `w i` of
words of a query is computed from `x i`. Neither is told `u` or `T`. -/
public theorem Common.BitwiseOracleProgram.exists_turing (told : FP x w) :
    ∃ (k : ℕ) (Q : Type) (_ : Finite Q) (M : OracleTuring k Q) (d : ℕ),
    ∀ i (u : ℝ) T, P.Allows u (x i) (w i) T → ∀ τ ≥ (bitSize (x i) + w i + T + 2) ^ d,
      (P.Halts u (x i) (w i) →
        ¬(M.party τ (bitsOf (x i))).CanReturn (fun _ (a : BitSequence) => a.length ≤ 64 * w i) none) ∧
      ∀ {I γ : Type} {O : I → Type} [Enc I] [∀ q, Enc (O q)] [Enc γ] (L : OracleClass I O) (Φ : PMF (Option γ) → Prop),
        P.Runs u (x i) (w i) L Φ → M.Runs τ (bitsOf (x i)) (64 * w i) L Φ := by
  obtain ⟨k, Q, finite, M, d, mimics⟩ := P.exists_mimics told
  refine ⟨k, Q, finite, M, d, fun i u T allowed τ late =>
    ⟨fun halts => (mimics i T τ late).ends (halts T allowed), fun L Φ ⟨halts, _, output⟩ => ?_⟩⟩
  refine ⟨(mimics i T τ late).ends (halts T allowed), fun K obeys => ?_⟩
  obtain ⟨μ, good, law⟩ := output T allowed _ obeys.onWords
  have sure := (prob_top (κ := K.onWords _) (m' := 0) (m := 0)).trans (Tape.mean_const (halts T allowed) 1)
  exact ⟨μ, good, fun y => ((mimics i T τ late).prob_says obeys.short sure y).symm.trans (law y)⟩

end

end QL
