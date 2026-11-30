/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Host.Stacks.Valued
import Crypto.Machine.Paths
import Crypto.Words.Memory
public import QL.Host.Stacks.Guest
import Crypto.Machine.Sober
public import QL.Machine.Recorded.Louder
import QL.Machine.Recorded.TraceSide
import QL.Prob.Distance.Rules
import QL.Data.Basic.Prefix
public import QL.Machine.Events.Traces
public import QLStatement.Base.Tie.Run.Strays
import Crypto.Machine.Space
import Crypto.Machine.Footprint

/-! # The trusted notions of time and chance: general facts, given programs as guests -/

public section

open scoped ENNReal

namespace QL

open Crypto Crypto.Comp ITree Tape

variable {α β : Type} [Enc α] [Enc β]

/-! ## Programs that halt in time -/

variable {x : α} {good ok ok' : β → Prop}

section
variable {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {A : Prog Ω Empty} {T T' S S' : ℝ} {told : List ℕ}

theorem TimeWithOracles.mono (h : TimeWithOracles ar A x T (space := S) ok told) (hT : T ≤ T') (hS : S ≤ S')
    (hg : ∀ y, ok y → ok' y) : TimeWithOracles ar A x T' (space := S') ok' told :=
  h.imp_right <| .imp fun _ h O r hr =>
    have ⟨halted, time, space, y, hy, out⟩ := h O r hr
    ⟨halted, time.trans hT, space.trans hS, y, hg y hy, out⟩

@[congr] theorem TimeWithOracles.congr (hT : T = T') (hok : ok = ok') (hS : S = S') :
    TimeWithOracles ar A x T ok told S ↔ TimeWithOracles ar A x T' ok' told S' := by rw [hT, hok, hS]

@[congr] theorem DeterministicTime.congr {A : Prog Empty Empty} (hT : T = T') (hok : ok = ok') (hS : S = S') :
    DeterministicTime A x T ok S ↔ DeterministicTime A x T' ok' S' := TimeWithOracles.congr hT hok hS

@[congr] theorem RandomizedTime.congr {A : CoinProgram} (hT : T = T') (hok : ok = ok') (hS : S = S') :
    RandomizedTime A x T ok told S ↔ RandomizedTime A x T' ok' told S' := TimeWithOracles.congr hT hok hS

/-- Memory never exceeds the steps. -/
theorem TimeWithOracles.later (h : TimeWithOracles ar A x T (space := S) ok told) (hT : T ≤ T' := by rfl)
    (hg : ∀ y, ok y → ok' y := by exact fun _ => id) : TimeWithOracles ar A x T' ok' told :=
  h.imp_right <| .imp fun N h O r hr => by
    have ⟨halted, time, _, y, hy, out⟩ := h O r hr
    refine ⟨halted, time.trans hT, le_trans (Nat.cast_le.2 ?_) (time.trans hT), y, hg y hy, out⟩
    obtain ⟨_, branch, rfl⟩ := List.mem_map.1 hr
    have := Prog.space_le_of_mem_exec (P := A) branch
    have := Prog.fp_start told (wordsOf x)
    dsimp only [Prog.outcome]; omega

private theorem says_more {D : Prog.Store} {m m' : ℕ} {y : β} (out : Says (D.result m) y) (le : m ≤ m') :
    Says (D.result m') y := (shows_of_says out).says ((says_iff_shows.1 out).1.trans_le le)

/-- In terms of the computation of the program. -/
theorem timeWith_iff :
    TimeWithOracles ar A x T (space := S) ok told ↔ A.Classical ∧ ∃ N, (treeOn ar.qsig A x N told).All fun es l =>
    ((A.length + (told.map Prog.wt).sum + l.2.steps + Trace.weight (Eff.charge ar.prices) es : ℕ) : ℝ) ≤ T ∧
      ((A.length + l.2.space : ℕ) : ℝ) ≤ S ∧ ∃ y, ok y ∧ Says (l.1.result N) y := by
  have paths N := forall_runsWith_iff (ar := ar) (P := A) (ps := told) (T := N) (m := N) (input := wordsOf x)
    (Φ := fun r k s => (k : ℝ) ≤ T ∧ (s : ℝ) ≤ S ∧ ∃ y, ok y ∧ Says r y)
  refine and_congr_right' ⟨.imp fun N h => ((paths N).1 h).mono fun _ _ h => h.2,
    fun ⟨N, all⟩ => ⟨max N ⌊T⌋₊, (paths _).2 ?_⟩⟩
  rw [Prog.tree_eq_of_total all.total (le_max_left ..)]
  exact all.mono fun _ _ ⟨time, space, y, hy, out⟩ =>
    ⟨le_max_of_le_right (Nat.le_floor time), time, space, y, hy, says_more out (le_max_left ..)⟩

/-- The time of a program is at least its length. -/
theorem TimeWithOracles.length_le (h : TimeWithOracles ar A x T (space := S) ok) : (A.length : ℝ) ≤ T :=
  have ⟨_, all⟩ := (timeWith_iff.1 h).2
  have ⟨_, _, time, _⟩ := all.exists
  le_trans (Nat.cast_le.2 (by omega)) time

/-- The output as a function of the last store. -/
theorem TimeWithOracles.exists_out (h : TimeWithOracles ar A x T (space := S) ok) :
    ∃ (N : ℕ) (out : Prog.Store × Cost → β),
    (treeOn ar.qsig A x N).All fun _ l =>
      ok (out l) ∧ Says (l.1.result N) (out l) ∧ l.2.steps ≤ T ∧ l.2.space ≤ S := by
  obtain ⟨N, all⟩ := (timeWith_iff.1 h).2
  obtain ⟨_, _, -, -, y₀, -⟩ := all.exists
  have : Nonempty β := ⟨y₀⟩
  refine ⟨N, fun l => Classical.epsilon fun y => ok y ∧ Says (l.1.result N) y,
    all.mono fun _ l ⟨time, space, out⟩ => ?_⟩
  obtain ⟨allowed, spelt⟩ := Classical.epsilon_spec out
  exact ⟨allowed, spelt, le_trans (Nat.cast_le.2 (by omega)) time, le_trans (Nat.cast_le.2 (by omega)) space⟩

/-- The program halts within `n` steps. -/
theorem TimeWithOracles.halts {n : ℕ} (h : TimeWithOracles ar A x T (space := S) ok) (hT : T ≤ n) :
    (A.tree ar.qsig 0 0 (.start [(wordsOf x).length] (wordsOf x)) n).All fun es l =>
      A.length + ([(wordsOf x).length].map Prog.wt).sum + l.2.steps + Trace.weight (Eff.charge ar.prices) es ≤ n := by
  obtain ⟨N, all⟩ := (timeWith_iff.1 h).2
  have short := all.mono (Ψ := fun es l => A.length + ([(wordsOf x).length].map Prog.wt).sum + l.2.steps +
      Trace.weight (Eff.charge ar.prices) es ≤ n)
    fun _ _ h => Nat.cast_le.1 (h.1.trans hT)
  rwa [Prog.tree_eq_of_steps_le (short.mono fun _ _ _ => by omega)]

/-- After `n` transitions the program has halted and shows its output in `n` bits. -/
theorem TimeWithOracles.all_tree {n : ℕ} (h : TimeWithOracles ar A x T (space := S) ok) (hT : T ≤ n)
    (hok : ∀ y, ok y → bitSize y < n) :
    (A.tree ar.qsig 0 0 (.start [(wordsOf x).length] (wordsOf x)) n).All fun _ l =>
      ∃ y, ok y ∧ Says (l.1.result n) y := by
  obtain ⟨N, out, all⟩ := h.exists_out
  rw [Prog.tree_eq_of_steps_le (all.mono fun _ _ ⟨_, _, steps, _⟩ => Nat.cast_le.1 (steps.trans hT))]
  exact all.mono fun _ l ⟨allowed, spelt, _⟩ => ⟨out l, allowed, (shows_of_says spelt).says (hok _ allowed)⟩

/-- Half of the bits of a string are ones. -/
private theorem count_bitsOf (y : β) : (bitsOf y).count true + 1 = leafCount y := by
  rw [bitsOf_eq, leafCount]
  induction enc y <;> simp [BinaryTree.prefixCode]
  omega

/-- What the memory shows is not much longer than the words that are not zero. -/
theorem Tape.Shows.bitSize_lt {mem a} {y : β} (shows : Shows mem a (true :: bitsOf y)) {C : Finset ℕ}
    (hC : ∀ a, mem a ≠ 0 → a ∈ C) : bitSize y < 128 * C.card := by
  have ones := shows.count_le hC
  have nodes := count_bitsOf y
  have len := length_bitsOf y
  simp only [List.count_cons_self, bitSize] at *
  omega

omit [DecidableEq Ω] in
/-- What the memory shows at the end of a run is not longer than steps, space and input allow. -/
theorem bitSize_le_of_path {N es l a} {y : β} (path : (treeOn ar.qsig A x N told).Path es l)
    (shows : Shows l.1.mem a (true :: bitsOf y)) :
    bitSize y ≤ 128 * (min l.2.steps l.2.space + (wordsOf x).length) := by
  obtain ⟨C, hC, card⟩ := Prog.exists_cells path
  have := shows.bitSize_lt hC
  omega

/-- The output is not longer than the memory and the input allow. -/
theorem TimeWithOracles.bitSize_le (h : TimeWithOracles ar A x T (space := S) ok) :
    TimeWithOracles ar A x T (space := S) fun y => ok y ∧ (bitSize y : ℝ) ≤ 128 * (min T S + (wordsOf x).length) := by
  obtain ⟨N, all⟩ := (timeWith_iff.1 h).2
  refine timeWith_iff.2 ⟨h.1, N, all.of_path fun es l path => ?_⟩
  obtain ⟨time, space, y, hy, spelt⟩ := all.path path
  refine ⟨time, space, y, ⟨hy, ?_⟩, spelt⟩
  have short := bitSize_le_of_path path (shows_of_says spelt)
  have steps : (l.2.steps : ℝ) ≤ T := le_trans (Nat.cast_le.2 (by omega)) time
  have cells : (l.2.space : ℝ) ≤ S := le_trans (Nat.cast_le.2 (by omega)) space
  exact (Nat.cast_le.2 short).trans (by push_cast; gcongr)

/-- The output is not longer than the time and the input allow. -/
theorem TimeWithOracles.bitSize_le_time {T : ℕ} (h : TimeWithOracles ar A x T (space := S) ok) :
    TimeWithOracles ar A x T (space := S) fun y => ok y ∧ bitSize y ≤ 128 * (T + (wordsOf x).length) :=
  h.bitSize_le.mono le_rfl le_rfl fun _ => .imp_right fun short =>
    Nat.cast_le.1 (short.trans (by push_cast; gcongr; exact min_le_left ..))

end

/-! ## The law of the output -/

private theorem boole_mono {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p → q) :
    (if p then 1 else 0 : ℝ≥0∞) ≤ if q then 1 else 0 := by
  split
  exacts [(ite_eq_left (h ‹_›)).ge, zero_le]

open Classical in
/-- The probability that `A` halts on fuel `N`, with steps and words in `B`, and that its memory shows a `good`
output. -/
@[expose] noncomputable def Tape.worthIn (A : CoinProgram) (x : α) (told : List ℕ) (B : ℕ → ℕ → Prop) (good : β → Prop)
    (N : ℕ) : ℝ≥0∞ :=
  worth fairCoin (treeOn coinQ A x N told) (fun l z =>
    if B (A.length + (told.map Prog.wt).sum + l.2.steps + price z) (A.length + l.2.space) ∧
      ∃ y, good y ∧ Shows l.1.mem (l.1.aregs 0) (true :: bitsOf y) then 1 else 0) [] (Quantum.Ket.zero 0)

section
variable {A : CoinProgram} {told : List ℕ} {B : ℕ → ℕ → Prop}

/-- The output `r` is good and took `k` steps and `s` words. -/
private def GoodIn (B : ℕ → ℕ → Prop) (good : β → Prop) {m : ℕ} (r : BitVec m) (k s : ℕ) : Prop :=
  B k s ∧ ∃ y, good y ∧ Says r y

theorem Tape.monotone_worthIn : Monotone (worthIn A x told B good) := fun _ _ le =>
  val_le_of_paths fun _ l path _ _ => ⟨l, Prog.path_tree_mono path le, fun _ => le_rfl⟩

open Classical in
private theorem prob_le_worthIn (N : ℕ) : (fairCoin.prob (m := N) A told N (wordsOf x) fun r =>
    GoodIn B good r.out r.cost r.space) ≤ worthIn A x told B good N :=
  OracleLaw.mean_le_avg.trans <| (avg_le_worth fun r k s _ => if GoodIn B good r k s then 1 else 0).trans <|
    worth_mono fun _ _ _ _ => boole_mono (.imp_right (.imp fun _ => .imp_right shows_of_says))

open Classical in
/-- What the memory shows at the end of a run is read by the runs that have more time and read more bits. -/
private theorem iSup_prob_eq (hA : A.Classical) : ⨆ N, (fairCoin.prob (m := N) A told N (wordsOf x) fun r =>
    GoodIn B good r.out r.cost r.space) = ⨆ N, worthIn A x told B good N := by
  refine (iSup_mono prob_le_worthIn).antisymm (iSup_le fun N => ?_)
  let cost (l : Prog.Store × Cost) (z : Transcript Arity.empty.withCoin) :=
    A.length + (told.map Prog.wt).sum + l.2.steps + price z
  let read (n : ℕ) (l : Prog.Store × Cost) (z : Transcript Arity.empty.withCoin) : ℝ≥0∞ :=
    if cost l z ≤ n then if GoodIn B good (l.1.result n) (cost l z) (A.length + l.2.space) then 1 else 0 else 0
  have later : Monotone read := fun n n' le l z => by
    by_cases time : cost l z ≤ n
    · exact (ite_eq_left time).trans_le ((boole_mono (.imp_right (.imp fun _ => .imp_right (says_more · le)))).trans_eq
        (ite_eq_left (time.trans le)).symm)
    · exact (ite_eq_right time).trans_le zero_le
  calc worthIn A x told B good N ≤ worth fairCoin (treeOn coinQ A x N told) (⨆ n, read n) [] _ := by
        refine worth_mono fun _ l _ z => ?_
        split
        · next shown =>
          obtain ⟨within, y, hy, shows⟩ := shown
          refine le_trans ?_ (le_iSup read (max (cost l z) (bitSize y + 1)) l z)
          exact ((ite_eq_left (le_max_left ..)).trans (ite_eq_left ⟨within, y, hy, shows.says (by omega)⟩)).ge
        · exact zero_le
    _ = ⨆ n, worth fairCoin (treeOn coinQ A x N told) (read n) [] _ := worth_iSup later
    _ ≤ _ := iSup_le fun n => le_iSup_of_le (max N n) <| le_trans (val_le_of_paths fun _ l path _ _ =>
        ⟨l, Prog.path_tree_mono path (le_max_left ..), fun μ => later (le_max_right ..) l μ.1⟩)
        ((OracleLaw.mean_eq_avg hA).trans (avg_eq_timely fun r k s _ => if GoodIn B good r k s then 1 else 0)).ge

private theorem ofReal_chance_eq_iSup (hA : A.Classical) :
    .ofReal (chance A x good told) = ⨆ N, worthIn A x told ⊤ good N := by
  simpa only [ofReal_chance, GoodIn, Pi.top_apply, Prop.top_eq_true, true_and] using iSup_prob_eq (B := ⊤) hA

/-- Once all runs have halted, the probability does not grow any more. -/
private theorem iSup_worthIn {N : ℕ} (total : (treeOn coinQ A x N told).Total) :
    ⨆ n, worthIn A x told B good n = worthIn A x told B good N := by
  refine (iSup_le fun n => (monotone_worthIn (le_max_left n N)).trans_eq ?_).antisymm (le_iSup _ N)
  rw [worthIn, treeOn, Prog.tree_eq_of_total total (le_max_right n N), worthIn]

end

section
variable {A : CoinProgram} {T S : ℝ} {N : ℕ} {out : Prog.Store × Cost → β} {told : List ℕ} [Enc.Injective β]

open Classical in
/-- The probability, if all runs have halted and show their outputs. -/
theorem ofReal_chance_eq (hA : A.Classical)
    (all : (A.tree coinQ 0 0 (.start told (wordsOf x)) N).All fun _ l => Says (l.1.result N) (out l)) :
    .ofReal (chance A x good told) = worth fairCoin (A.tree coinQ 0 0 (.start told (wordsOf x)) N)
      (fun l _ => if good (out l) then 1 else 0) [] (Quantum.Ket.zero 0) := by
  rw [ofReal_chance_eq_iSup hA, iSup_worthIn all.total]
  exact (worth_mono fun _ _ path _ => boole_mono fun ⟨_, _, hy, e⟩ => e.unique (shows_of_says (all.path path)) ▸ hy)
    |>.antisymm (worth_mono fun _ _ path _ => boole_mono fun hy => ⟨trivial, _, hy, shows_of_says (all.path path)⟩)

omit [Enc β] [Enc.Injective β] in
/-- The law of a function of the result of a computation with coins that always ends. -/
private theorem exists_law_of_total {γ : Type} {t : Comp coinQ γ} (classical : t.Classical) {out : γ → β}
    (all : t.All fun _ a => ok (out a)) : ∃ ν : PMF β, (∀ y, ν y ≠ 0 → ok y) ∧
      ∀ f : β → ℝ≥0∞, worth fairCoin t (fun a _ => f (out a)) [] (Quantum.Ket.zero 0) = ∑' y, ν y * f y := by
  obtain ⟨_, a₀, -⟩ := all.exists_path
  refine ⟨(lawOf fairCoin t []).map fun z => out (z.1.getD a₀), fun y hy => ?_, fun f => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
    obtain ⟨_, a, e, path⟩ := exists_path_of_lawOf all.total classical hz
    exact e ▸ all.path path
  · rw [worth_eq_lawOf classical, PMF.tsum_map_mul]
    refine tsum_congr fun ⟨o, z⟩ => ?_
    cases o <;> simp [lawOf_none all.total classical]

open Classical in
private theorem exists_law_of_all (hA : A.Classical)
    (all : (treeOn coinQ A x N told).All fun _ l => ok (out l) ∧ Says (l.1.result N) (out l)) :
    ∃ ν : PMF β, (∀ y, ν y ≠ 0 → ok y) ∧ (∀ good, chance A x good told = ν.prob {y | good y}) ∧
      ∀ f : β → ℝ≥0∞, Tape.val fair (treeOn coinQ A x N told) (fun l _ => f (out l)) () = ∑' y, ν y * f y := by
  obtain ⟨ν, supp, mean⟩ := exists_law_of_total (hA.tree N) (all.mono fun _ _ => And.left)
  refine ⟨ν, supp, fun good => ?_, fun f => ?_⟩
  · rw [← ENNReal.ofReal_eq_ofReal_iff (chance_nonneg ..) (PMF.pr_nonneg ..), PMF.ofReal_pr, PMF.toOuterMeasure_apply,
      ofReal_chance_eq hA (all.mono fun _ _ => And.right), mean fun y => if good y then 1 else 0]
    exact tsum_congr fun y => by by_cases hy : good y <;> simp [hy]
  · exact (worth_fairCoin (hA.tree N) _).symm.trans (mean f)

/-- The outputs have a law. -/
theorem RandomizedTime.exists_law (h : RandomizedTime A x T (space := S) ok) :
    ∃ ν : PMF β, (∀ y, ν y ≠ 0 → ok y) ∧ ∀ good, chance A x good = ν.prob {y | good y} :=
  have ⟨_, _, all⟩ := TimeWithOracles.exists_out h
  have ⟨ν, supp, pr, _⟩ := exists_law_of_all h.1 (all.mono fun _ _ h => ⟨h.1, h.2.1⟩)
  ⟨ν, supp, pr⟩

theorem RandomizedTime.chance_add_not (h : RandomizedTime A x T (space := S) ok) (good : β → Prop) :
    chance A x good + chance A x (¬good ·) = 1 := by
  obtain ⟨ν, -, pr⟩ := h.exists_law
  rw [pr, pr]
  exact ν.pr_add_pr_compl _

end

/-! ## Given programs as guests -/

namespace Tape

variable {Ω γ : Type} {ar : Arity Ω Empty} {P : Prog Ω Empty} {ps : List ℕ} {T m : ℕ} {input : List Word}

/-- A path of a classical program has the output and the exchanges of an execution. -/
theorem _root_.QL.Executes.of_calls [DecidableEq Ω] {B : Behavior (Sight ar) γ} {spells : BitVec m → γ → Prop}
    (h : Executes ar ⊤ ps input P B spells) (hP : P.Classical) {es l}
    (path : (P.tree ar.qsig 0 0 (.start ps input) T).Path es l) :
    ∃ seen y, B seen (some y) ∧ spells (l.1.result m) y ∧ Machine.exchanges (seen.map (·.1)) = Trace.exchanges es := by
  obtain ⟨_, _, _, run, halted, out, -, -, side⟩ := exists_halted_of_path (m := m) path
  exact out ▸ side ▸ h.side run (weight_ne_zero hP run halted) fun _ _ => trivial

end Tape

variable {M T n : ℕ}

/-- The guest returns the first `n` words of the output; its input is copied. -/
theorem returns_treeOn {Ω : Type} {Θ : QSig Ω Empty} {A : Prog Ω Empty} {N : ℕ} (hA : A.Classical)
    (all : (treeOn Θ A x N).All fun _ l => (l.2.steps : ℝ) ≤ T ∧ (l.2.space : ℝ) ≤ M) :
    Tape.Returns A Θ (wordsOf x) n ((treeOn Θ A x N).map fun l => readWords l.1.mem (l.1.aregs 0) n) T
      (M + (wordsOf x).length) := by
  refine ⟨hA, Prog.Runs.map ((Prog.runs_guest all.total).of_path ?_)⟩
  rintro _ _ _ κ path ⟨rfl, steps, space⟩
  have time := Nat.cast_le.1 (all.path path).1
  have room := Nat.cast_le.1 (all.path path).2
  exact ⟨κ, le_rfl, rfl, by omega, by omega⟩

/-- The same with the calls of the recorder, in twice the time. -/
theorem returns_treeOn_louder {Ω : Type} {ar : Arity Ω Empty} {A : Prog Ω Empty} {N : ℕ} (hA : A.Classical)
    (all : (treeOn ar.qsig A x N).All fun _ l => (l.2.steps : ℝ) ≤ T ∧ (l.2.space : ℝ) ≤ M) :
    Tape.Returns (Machine.louder A) (Machine.Rec ar) (wordsOf x) n ((treeOn (Machine.Rec ar) (Machine.louder A) x N).map
      fun l => readWords l.1.mem (l.1.aregs 0) n) (2 * T) (M + (wordsOf x).length) := by
  refine returns_treeOn (Machine.classical_louder hA) ((Machine.all_tree_louder all).mono ?_)
  rintro _ l ⟨l₀, ⟨-, twice, room⟩, steps, space⟩
  rw [Nat.cast_le] at steps space ⊢
  exact ⟨by omega, Nat.cast_le.2 (room.trans space)⟩

/-- What the guest returns is written by a run of the program. -/
theorem TimeWithOracles.ran {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {A : Prog Ω Empty}
    (h : TimeWithOracles ar A x T (space := M) fun y : β => ok y ∧ bitSize y < 64 * n) :
    ∃ t, Tape.Returns A ar.qsig (wordsOf x) n t T (M + (wordsOf x).length) ∧
      t.All fun es ws => ∃ y, ok y ∧ true :: bitsOf y <+: unpack ws ∧ ∃ (O : Oracle ar) (N m : ℕ),
        ∃ r ∈ runsWith A [(wordsOf x).length] N (wordsOf x) O m,
          r.halted ∧ Says r.out y ∧ r.side.reverse = Trace.exchanges es := by
  obtain ⟨N, out, all⟩ := h.exists_out
  refine ⟨_, returns_treeOn h.1 (all.mono fun _ _ h => h.2.2), all_map.2 (all.of_path fun _ l path => ?_)⟩
  obtain ⟨⟨allowed, short⟩, spelt, -⟩ := all.path path
  obtain ⟨O, _, r, run, halted, e, -, -, side⟩ := exists_halted_of_path (m := N) path
  exact ⟨out l, allowed, (shows_of_says spelt).prefix_unpack short, O, _, N, r, run, halted, e ▸ spelt, side⟩

theorem TimeWithOracles.returns {Ω : Type} [DecidableEq Ω] {ar : Arity Ω Empty} {A : Prog Ω Empty}
    (h : TimeWithOracles ar A x T (space := M) fun y : β => ok y ∧ bitSize y < 64 * n) :
    ∃ t, Tape.Returns A ar.qsig (wordsOf x) n t T (M + (wordsOf x).length) ∧
      t.All fun _ ws => ∃ y, ok y ∧ true :: bitsOf y <+: unpack ws :=
  h.ran.imp fun _ h => ⟨h.1, h.2.mono fun _ _ h => h.imp fun _ h => ⟨h.1, h.2.1⟩⟩

/-- With coins, the mean over the runs of the guest is bounded by the law of the output. -/
theorem RandomizedTime.returns [Enc.Injective β] {A : CoinProgram}
    (h : RandomizedTime A x T (space := M) fun y : β => ok y ∧ bitSize y < 64 * n) :
    ∃ t, Tape.Returns A coinQ (wordsOf x) n t T (M + (wordsOf x).length) ∧
      (t.All fun _ ws => ∃ y, ok y ∧ true :: bitsOf y <+: unpack ws) ∧
      ∃ ν : PMF β, (∀ y, (ν y).toReal = chance A x (· = y)) ∧ (∀ y, ν y ≠ 0 → ok y) ∧
        ∀ f : β → ℝ≥0∞, Tape.val fair t (fun ws _ => said f (unpack ws)) () ≤ ∑' y, ν y * f y := by
  obtain ⟨N, out, all⟩ := TimeWithOracles.exists_out h
  obtain ⟨ν, supp, pr, mean⟩ :=
    exists_law_of_all (ok := fun y => ok y ∧ bitSize y < 64 * n) h.1 (all.mono fun _ _ h => ⟨h.1, h.2.1⟩)
  have start : (treeOn coinQ A x N).All fun _ l =>
      ok (out l) ∧ true :: bitsOf (out l) <+: unpack (readWords l.1.mem (l.1.aregs 0) n) :=
    all.mono fun _ _ ⟨⟨allowed, short⟩, spelt, _⟩ => ⟨allowed, (shows_of_says spelt).prefix_unpack short⟩
  refine ⟨_, returns_treeOn h.1 (all.mono fun _ _ h => h.2.2), all_map.2 (start.mono fun _ l h => ⟨out l, h⟩), ν,
    fun y => ((pr _).trans (ν.pr_singleton y)).symm, fun y hy => (supp y hy).1, fun f => ?_⟩
  rw [val_map, ← mean]
  exact val_mono good_fair (fun _ _ path _ => said_le (start.path path).2) _

/-! ## From valuations of runs to probabilities -/

section
variable {P : CoinProgram} {B : ℝ≥0∞}

open Classical in
private theorem worthIn_eq_val {told D} (N : ℕ) : worthIn P x told D good N =
    Tape.val (drawn fairCoin) (cutRun Arity.empty.withCoin P told 0 N (wordsOf x)) (fun l μ => l.1.elim 0 fun C =>
      if D (P.length + (told.map Prog.wt).sum + l.2.steps + price μ.1) (P.length + l.2.space) ∧
        ∃ y, good y ∧ Shows C.mem (C.aregs 0) (true :: bitsOf y) then 1 else 0) (Seen.start _ 0) := by
  rw [worthIn, worth, treeOn, Prog.tree, tree_eq_ptree, Tape.val_bind]
  congr 1; funext ⟨o, κ⟩ μ
  cases o <;> rfl

open Classical in
theorem Tape.Priced.chance_le [Enc.Injective β] (h : Priced P [(wordsOf x).length] (wordsOf x) M fair 0
    (fun l _ => said (fun y => if good y then 1 else 0) l) () B) : .ofReal (chance P x good) ≤ B := by
  by_cases hP : P.classical
  swap
  · exact ofReal_chance.trans_le (iSup_le fun _ => (OracleLaw.mean_eq_zero hP).trans_le zero_le)
  refine (ofReal_chance_eq_iSup hP).trans_le (iSup_le fun N => (worthIn_eq_val N).trans_le
    (le_trans (val_mono good_drawn (fun _ ⟨o, κ⟩ _ μ => ?_) _) (h.fair_to_drawn hP N)))
  obtain _ | D := o
  · exact zero_le
  refine le_trans ?_ (le_add_self.trans le_pay)
  dsimp only [Option.elim]
  split
  · next shown =>
    obtain ⟨-, y, hy, shows⟩ := shown
    simpa [hy] using shows.le_said fun y => if good y then 1 else 0
  · exact zero_le

open Classical in
/-- A program that halts after finitely many steps in the mean has a good output unless it has a bad one. -/
theorem Tape.Priced.le_chance {F} (hP : P.Classical) (h : Priced P [(wordsOf x).length] (wordsOf x) M fair 0
      (fun l _ => said (fun y => @ite _ (¬good y) (propDecidable _) 1 0) l) () B)
    (h' : Priced P [(wordsOf x).length] (wordsOf x) M fair 1 F () T) : 1 - B ≤ .ofReal (chance P x good) := by
  have limit := (ENNReal.Tendsto.mul_const ENNReal.tendsto_inv_nat_nhds_zero (b := T) (.inr (by simp))).const_add
    (.ofReal (chance P x good) + B)
  rw [zero_mul, add_zero] at limit
  refine tsub_le_iff_right.2 (ge_of_tendsto limit ((Filter.eventually_gt_atTop 0).mono fun n hn => ?_))
  have all := all_ptree (Θ := coinQ) (w := 0) (.root P 0 id 0 (.start [(wordsOf x).length] (wordsOf x))) n
  grw [ofReal_chance_eq_iSup hP, ← le_iSup _ n, worthIn_eq_val, ← h.fair_to_drawn hP n, ← h'.fair_to_drawn hP n,
    ← averages_drawn.val_mul, ← averages_drawn.val_add, ← averages_drawn.val_add]
  refine (val_drawn_one all.total).ge.trans (val_mono good_drawn (fun _ ⟨o, κ⟩ path μ => ?_) _)
  obtain _ | D := o
  · refine le_add_left ((ENNReal.inv_mul_cancel (a := n) (by simpa using hn.ne') (by simp)).ge.trans ?_)
    exact mul_le_mul_right (le_pay.trans' (by simpa using all.path path rfl)) _
  refine le_add_right ((le_or_gt 1 _).elim le_add_left fun small => le_add_right ?_)
  obtain ⟨y, shows, allowed⟩ := exists_shows (le_add_self.trans_lt (pay_lt small).2)
  exact (ite_eq_left ⟨trivial, y, by_contra fun bad => by simp [bad] at allowed, shows⟩).ge

end

/-! ## Guests that need not halt -/

/-- A guest that keeps to the bounds on every path is followed to its end. -/
theorem Tape.Returns.tried {Ω : Type} {Θ : QSig Ω Empty} {A : Prog Ω Empty} {q n t T S} (h : Returns A Θ q n t T S) :
    Tape.tried A Θ q n T S = t := by
  refine rel_eq.1 (rel_map_left.2 ((rel_bounded (h.runs.rel_tree (T := T) fun _ _ _ _ _ h => h.2.1) h.runs.total
    ?_).mono ?_))
  · exact fun _ _ ⟨_, le, _, steps, space⟩ => ⟨le.1.trans steps, le.2.trans space⟩
  · rintro _ _ ⟨l, rfl, _, -, e, -⟩
    exact e.symm

/-- A result of `n` words is read off the end of a path of the program. -/
private theorem path_of_tried {A : CoinProgram} {q S es ws} (path : (tried A coinQ q n T S).Path es ws)
    (whole : ws.length = n) : ∃ l, (A.tree coinQ 0 0 (.start [q.length] q) T).Path es l ∧
      ws = readWords l.1.mem (l.1.aregs 0) n := by
  obtain ⟨_ | G, inner, rfl⟩ := path_map.1 path
  · simp at whole
  obtain ⟨κ, guest⟩ := path_of_clocked inner
  obtain ⟨l, run, store, -⟩ := (Prog.tree_guest ..).path guest
  obtain rfl : G = l.1.forget := store
  exact ⟨l, run, rfl⟩

/-- What a guest returns is the output of a run of the program. -/
theorem Tape.Returns.ran {A : CoinProgram} {q u S es ws} (h : Returns A coinQ q n u T S) (path : u.Path es ws) :
    ∃ (O : Oracle _) (N : ℕ), ∃ r ∈ runsWith A [q.length] N q O (64 * n),
      r.halted ∧ unpack ws = bitList r.out ∧ r.side.reverse = Trace.exchanges (ar := Arity.empty.withCoin) es := by
  obtain ⟨l, run, rfl⟩ := path_of_tried (h.tried ▸ path) (h.length path)
  obtain ⟨O, N, r, mem, halted, out, -, -, side⟩ := exists_halted_of_path (m := 64 * n) run
  exact ⟨O, N, r, mem, halted, by rw [← Prog.toWords_readBits_words, unpack_toWords, out, Prog.Store.result], side⟩

end QL
