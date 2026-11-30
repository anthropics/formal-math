/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Run
public import ConsistencyDefs.Turing
public import Crypto.Machine.ClassicalRun
import CryptoConsistency.Theorems.Functions
import QL.Consistency.Around
import QL.Host.Stacks.Given
import QL.Close.Short.ToPoly
import CryptoConsistency.TuringToMachine.InSpace
import Crypto.Machine.Sober
import QL.Given.Interp.Until
import Crypto.Machine.Paths
import Crypto.Words.Memory
import Crypto.Asm.LongRuns
public import QL.Tactic.Small
public import PaperDetails.Common.Tree

/-! # Polynomial memory in the statements is polynomial space on Turing machines

The library `Crypto` proves this for programs that are told the number of bits of their input. The space of the host of
`Consistency/Around` is bounded through its steps (`Code.within_of_long`), so the time is bounded by `2^poly` on both
sides. -/

namespace QL

open Crypto Complexity Machine Tape Asm ITree Around
open Prog (Store)
open scoped PolyBd

/-! ## The host of a program that answers by one bit -/

/-- Told `p` and given `l`, the program halts within `T` steps and `S` words, and the bit `j` of its result is `b`. -/
structure GivesBit (P : Prog Empty Empty) (p : ℕ) (l : List Word) (T S j : ℕ) (b : Bool) : Prop
    extends HaltsIn P [p] l T S where
  bit : ∃ y : Word, P.output noOracle [p] 0 T l 64 = .done y ∧ y.getLsbD j = b

theorem exists_runs_answer {ι : Type} {n p : ι → ℕ} {l : ι → List Word} {u : ι → List Bool}
    (number : Poly (atHost n l) p) (string : Poly (atHost n l) u) (small : ∀ i, p i ≤ room (n i))
    (short : ∀ i, (u i).length ≤ 64 * room (n i)) {G : Prog Empty Empty} (plain : G.Classical) (j yes no : Word) :
    ∃ (c : Code Empty Empty) (t : ℕ → ℕ), PolyBd t ∧ c.Classical ∧
      ∀ i T S b, GivesBit G (p i) (inputWords (u i)) T S j.toNat b →
        c.Runs noOracle Arity.empty.prices (inMemory (.Iio (t (n i))) (t (n i) + S : ℕ)) 0 (.start [n i] (l i))
          (.done ()) fun _ D k => D.result 64 = (bif b then yes else no) ∧ k ≤ t (n i) + T := by
  obtain ⟨c, t, ht, classical, runs⟩ := exists_runs_around number string small short G j yes no
  refine ⟨c, t, ht, classical plain, ?_⟩
  rintro i T S _ ⟨halts, y, output, rfl⟩
  have run := runs i [n i] T S rfl halts
  rw [output, map_done, Subsingleton.elim 0 Arity.empty.prices] at run
  exact run.at_result.mono fun _ _ _ ⟨result, time⟩ => ⟨result.symm, le_of_add_le_right time⟩

/-! ## From the statements to Turing machines -/

/-- The bit after the leading one is the answer. -/
theorem DeterministicTime.givesBit {P : Prog Empty Empty} {s : List Bool} {T S : ℕ} {b : Bool}
    (h : DeterministicTime P s T (space := S) (· = b)) :
    GivesBit P (wordsOf s).length (wordsOf s) T S 1 b := by
  obtain ⟨plain, N, all⟩ := timeWith_iff.1 h
  norm_cast at all
  have same := Prog.tree_eq_of_steps_le (T := T) (all.mono fun _ _ h => by omega)
  obtain ⟨r, ends⟩ : ∃ r, treeOn _ P s N = .done r := (plain.tree N).eq_done all.total
  refine ⟨⟨haltsOn_iff.2 (same ▸ all.mono fun _ _ h => by omega), same ▸ all.mono fun _ _ h => by omega⟩,
    r.1.result 64, by rw [Prog.output, same]; exact congrArg _ ends, ?_⟩
  obtain ⟨-, -, b, rfl, spelt⟩ := (ends ▸ all :).result
  have two : [true, b] <+: .ofFn fun i : Fin N => (r.1.result N).getLsbD i := .trans (by cases b <;> decide) spelt
  have wide : 1 < N := two.length_le.trans_eq List.length_ofFn
  have bit : (r.1.result N).getLsbD 1 = b := ((two.getElem Nat.one_lt_two).trans (List.getElem_ofFn _)).symm
  simpa only [Store.result, getLsbD_readBits _ _ _ _ wide, getLsbD_readBits _ _ _ _ (show 1 < 64 by decide)] using bit

open Classical in
theorem mem_pspace_of_dtime {L : Language Bool} {P : Prog Empty Empty} {c : ℕ}
    (h : ∀ s, DeterministicTime P s (2 ^ (bitSize s + 2) ^ c : ℕ) (space := ((bitSize s + 2) ^ c : ℕ)) (· =
      decide (s ∈ L))) :
    L ∈ TM2.PSPACE := by
  have string : Poly (atHost List.length inputWords) fun s => s := atHost_take.congr take_inputBits_inputWords
  obtain ⟨host, t, ht, plain, runs⟩ := exists_runs_answer string.wordsOf.list_length string.bitsOf
    (fun s => (length_wordsOf_le_bitSize _).trans ((bitSize_bits_le s).trans (by unfold room; omega)))
    (fun s => (bitSize_bits_le s).trans (by unfold room; omega)) (h []).1 1 1 0
  let code := host.seq (.atom (.acopy 2 (.lit 1)))
  let S n := (4 * n + 4) ^ c
  let B n := t n + 1 + S n + 1
  obtain ⟨d, hd⟩ := ((code.polyBd_longBound (B := B) .var (by simp only [B, S]; poly_bd)).add (.const 1)).le_poly
  refine polySpaceStr_iff.1 ⟨code.assemble, d, Code.Classical.assemble ⟨plain, trivial⟩, fun s => ?_⟩
  have size : (bitSize s + 2) ^ c ≤ S s.length := Nat.pow_le_pow_left (by have := bitSize_bits_le s; omega) c
  have guest := DeterministicTime.givesBit (T := 2 ^ S s.length) (S := S s.length)
    ((h s).mono (Nat.cast_le.2 (Nat.pow_le_pow_right two_pos size)) (Nat.cast_le.2 size) fun _ => id)
  have hosted := runs s (2 ^ S s.length) (S s.length) (decide (s ∈ L)) (by rwa [inputWords_bitsOf])
  have run : code.Runs noOracle Arity.empty.prices (inMemory (.Iio (B s.length)) (B s.length)) 0
      (.start [s.length] (inputWords s)) (.done ()) fun _ D k =>
        HoldsString [decide (s ∈ L)] D ∧ k ≤ 2 ^ B s.length := by
    refine .seq_done (.mono (hosted.enlarge (le_inMemory (Set.Iio_subset_Iio (by simp only [B]; omega))
      (Nat.cast_le.2 (by simp only [B]; omega)))) ?_)
    rintro _ D k ⟨result, time⟩
    refine .atom trivial ⟨⟨by simp, fun i hi => ?_⟩, le_trans ?_ (add_le_two_pow le_rfl)⟩
    · obtain rfl := Nat.lt_one_iff.1 hi
      refine (getLsbD_readBits D.mem (D.aregs 0) 64 0 (by decide)).symm.trans ?_
      rw [show Crypto.readBits .. = _ from result]
      cases decide (s ∈ L) <;> rfl
    · have step : (Asm.Atom.acopy 2 (.lit 1)).steps D = 1 := by simp
      omega
  obtain ⟨time, space⟩ := Code.within_of_long (ar := .empty) (Inp := (· = inputWords s)) (t := fun _ => .done ())
    le_rfl fun l hl => hl ▸ run.mono fun _ _ _ h => h.2
  exact ⟨le_of_add_le_right (hd _), _, .inSpace (.of_code (run.mono fun _ _ _ h => h.1) time Nat.one_le_two_pow)
    (Prog.AtHalt.imp space fun _ h => h.trans (le_of_add_le_left (hd _)))⟩

/-! ## From Turing machines to the statements -/

/-- A language in PSPACE is decided in the format of the library, in time `2^poly` and polynomial memory. -/
theorem exists_givesBit {L : Language Bool} [DecidablePred (· ∈ L)] (h : L ∈ TM2.PSPACE) :
    ∃ (G : Prog Empty Empty) (B : ℕ → ℕ), PolyBd B ∧ G.Classical ∧ ∀ s N, s.length ≤ N →
      GivesBit G s.length (inputWords s) (2 ^ B N) (B N) 0 (decide (s ∈ L)) := by
  obtain ⟨G, c, plain, bounds, out⟩ := TuringToMachine.polySpaceExpTimeStr h
  refine ⟨G, poly c, .poly c, plain, fun s N bits => ?_⟩
  obtain ⟨time, space⟩ := bounds s.length
  have below := poly_mono c bits
  have later := Nat.pow_le_pow_right two_pos below
  have all := Prog.within_iff.1 (time.mono later) (inputWords s) trivial
  obtain ⟨_, ends, -⟩ := time.tree_eq_final plain (l := inputWords s) trivial
  refine ⟨⟨haltsOn_iff.2 (all.mono fun _ _ => le_of_add_le_left), all.of_path fun _ _ path =>
    (le_of_add_le_right (Prog.spaceWithin_iff.1 space _ trivial _ _ _ path)).trans below⟩, _,
    (time.output_eq trivial later 64).trans (congrArg _ ends), ?_⟩
  exact (((out s).2.final plain).getLsbD_result Nat.one_pos (by decide)).trans (decide_eq_decide.2 .rfl)

open Classical in
theorem exists_dtime_of_mem_pspace {L : Language Bool} (h : L ∈ TM2.PSPACE) : ∃ (P : Prog Empty Empty) (c : ℕ),
    ∀ s, DeterministicTime P s (2 ^ (bitSize s + 2) ^ c : ℕ) (space := ((bitSize s + 2) ^ c : ℕ))
      (· = decide (s ∈ L)) := by
  obtain ⟨G, B, hB, plainG, answers⟩ := exists_givesBit h
  have words (s : List Bool) : s.length ≤ 64 * (wordsOf s).length :=
    ((length_lt_leafCount _).le.trans (gives_wordsOf s).begins.size_le).trans (by omega)
  have string : Poly (atHost (fun s : List Bool => (wordsOf s).length) wordsOf) fun s => s :=
    atHost_bits.of_prefix fun s => (gives_wordsOf s).begins.mono (by unfold room; omega)
  obtain ⟨host, t, ht, plain, runs⟩ := exists_runs_answer string.list_length string
    (fun s => (words s).trans (by unfold room; omega)) (fun s => (words s).trans (by unfold room; omega)) plainG 0 3 1
  obtain ⟨e, he⟩ := ht.le_poly
  let S n := poly e n + B n + 1
  obtain ⟨d, hd⟩ := ((host.polyBd_longBound (B := S) .var (by simp only [S]; poly_bd)).add (.const 6)).le_poly
  refine ⟨host.assemble, d + 1, fun s => timeWith_iff.2 ⟨plain.assemble, ?_⟩⟩
  have bits : s.length ≤ bitSize s := (length_lt_leafCount s).le.trans (leafCount_le_length_bitsOf s)
  have told := length_wordsOf_le_bitSize s
  generalize bitSize s = N at *
  have large := (hd N).trans (poly_le_pow d N)
  have own : t (wordsOf s).length ≤ poly e N := (he _).trans (poly_mono e told)
  have run := (runs s _ _ _ (answers s N bits)).enlarge (N := inMemory (.Iio (S N)) (S N))
    (le_inMemory (Set.Iio_subset_Iio (by simp only [S]; omega)) (Nat.cast_le.2 (by simp only [S]; omega)))
  have steps : t (wordsOf s).length + 2 ^ B N ≤ 2 ^ S N :=
    (Nat.add_le_add_right own _).trans (add_le_two_pow le_rfl)
  obtain ⟨time, space⟩ := Code.within_of_long (ar := .empty) (Inp := (· = wordsOf s)) (t := fun _ => .done ()) told
    (by rintro _ rfl; exact run.mono fun _ _ _ h => h.2.trans steps)
  replace time := time.mono (Nat.pow_le_pow_right two_pos (le_of_add_le_left large))
  have all := Prog.within_iff.1 time _ rfl
  refine ⟨_, all.of_path fun _ r path => ⟨Nat.cast_le.2 (all.path path),
    Nat.cast_le.2 ((Prog.spaceWithin_iff.1 space _ rfl _ _ _ path).trans (le_of_add_le_left large)), _, rfl, ?_⟩⟩
  obtain ⟨_, -, _, -, _, ⟨result, -⟩, -⟩ :=
    ((decode_start (ps := [_]) (by simp) _).symm ▸ run).assemble_steps.path_tree path
  refine ProgramTable.says_result (j := 64) (Nat.pow_le_pow_right (n := 2) (i := 6) two_pos (by omega)) ?_
  rw [show r.1.result 64 = _ from result]
  cases decide (s ∈ L) <;> unfold Says <;> decide

open Classical in
/-- A language of strings of bits is in PSPACE (a Turing machine, Mathlib's `TM2`, decides it on stacks of polynomial
height) iff it is decided in the format `DeterministicTime` with a polynomial bound for the memory and `2^poly` for the
time. -/
public theorem mem_pspace_iff {L : Language Bool} : L ∈ TM2.PSPACE ↔ ∃ (P : Prog Empty Empty) (c : ℕ),
    ∀ s, DeterministicTime P s (2 ^ (bitSize s + 2) ^ c : ℕ) (space := ((bitSize s + 2) ^ c : ℕ))
      (· = decide (s ∈ L)) :=
  ⟨exists_dtime_of_mem_pspace, fun ⟨_, _, h⟩ => mem_pspace_of_dtime h⟩

end QL
