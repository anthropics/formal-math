/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Circuits
public import ConsistencyDefs.Classes
import CryptoConsistency.BoundedError.BQP
import CryptoConsistency.BoundedError.Clock
import CryptoConsistency.BoundedError.Vote
import CryptoConsistency.Coins.Draw
import CryptoConsistency.Coins.Tape
import CryptoConsistency.Deterministic.P
import CryptoConsistency.Deterministic.PSPACE
import CryptoConsistency.Languages.Inclusions
import CryptoConsistency.Theorems.Functions

/-! # The classes of the machine are those of Turing machines and circuits

Explicit bounds on the overhead, for every running time, are in `turing_simulates_machine` and
`circuits_simulate_machine`. -/

namespace Crypto.Complexity

variable {k : Model} {p : ℝ} {L : Language Bool}

/-! ## Against Turing machines and circuits -/

open Classical in
/-- P by string functions: the machine puts out the verdict as a string of one bit. -/
public theorem mem_P_iff_polyTimeStr : L ∈ Machine.P ↔ Machine.PolyTimeStr fun x => [decide (x ∈ L)] := by
  simp only [mem_P_iff_bitList, bitList_verdictBit]

/-- P on the machine is P. -/
public theorem P_eq : Machine.P = TM2.P := Set.ext fun _ => mem_P_iff_polyTimeStr.trans polyTimeStr_iff

/-- BPP on the machine is BPP. -/
public theorem BPP_eq : Machine.BPP = TM2.BPP := by
  have cast {q : ℚ} : (2 / 3 : ℝ) ≤ q ↔ 2 / 3 ≤ q := by rw [← Rat.cast_le (K := ℝ)]; norm_num
  simp only [TM2.BPP, ← cast, ← P_eq]
  exact Set.ext fun _ => ⟨fun h => h.won.exists_predicate, fun ⟨_, hK, _, h⟩ => .of_predicate hK h⟩

open Classical in
/-- PSPACE by string functions: no coin, and bounds on the words of the input only. -/
public theorem mem_PSPACE_iff_polySpaceStr : L ∈ Machine.PSPACE ↔ Machine.PolySpaceStr fun x => [decide (x ∈ L)] :=
  ⟨fun h => (PutsVerdict.of_wonAtZero h.won.atZero).polySpaceStr, fun h => mem_PSPACE_of_turing (polySpaceStr_iff.1 h)⟩

/-- PSPACE on the machine is PSPACE. -/
public theorem PSPACE_eq : Machine.PSPACE = TM2.PSPACE :=
  Set.ext fun _ => mem_PSPACE_iff_polySpaceStr.trans polySpaceStr_iff

/-- BQP needs no coin: a program without oracles halts in polynomial time, mostly with the verdict. -/
public theorem mem_BQP_iff : L ∈ Machine.BQP ↔ ∃ (P : Prog Empty Empty) (c : ℕ),
    (∀ n, P.Uses .empty [n] { time := poly c n }) ∧
      ∀ x, 2 / 3 ≤ Machine.outProb P (poly c x.length) x (verdictBit L x) := by
  simp only [Prog.uses_time_iff]
  exact ⟨fun h => h.won.clock_withCoin.imp fun _ => .imp fun _ => solves_withCoin_iff.1,
    fun ⟨_, c, h⟩ => ⟨_, c, trivial, solves_withCoin_iff.2 h⟩⟩

/-- BQP on the machine is BQP. -/
public theorem BQP_eq : Machine.BQP = TM2.BQP :=
  Set.ext fun _ => by simp only [mem_BQP_iff, Prog.uses_time_iff, TM2.mem_BQP_iff]

/-- P, BPP, PSPACE and BQP on the machine are those of Turing machines and uniform circuits. -/
public theorem machine_eq_standard :
    Machine.P = TM2.P ∧ Machine.BPP = TM2.BPP ∧ Machine.PSPACE = TM2.PSPACE ∧ Machine.BQP = TM2.BQP :=
  ⟨P_eq, BPP_eq, PSPACE_eq, BQP_eq⟩

/-- A member of P, hence of every class: the strings whose first bit is 1. -/
public theorem startsWithOne_mem_P : ({x | x.head? = some true} : Language Bool) ∈ Machine.P :=
  have ⟨c, time⟩ := exists_within_stop
  mem_P_iff.2 ⟨stop, c, rfl, time, fun _ => result_stop (time _)⟩

/-! ## The error does not matter -/

/-- Any constant between one half and one defines the same class, with the coin and with qubits. -/
public theorem polyTime_eq_two_thirds (half : 1 / 2 < p) (one : p < 1) : PolyTime k p = PolyTime k (2 / 3) :=
  Set.ext fun _ => ⟨fun h => h.won.amplify half (by norm_num), fun h => h.won.amplify (by norm_num) one⟩

/-- An inverse polynomial advantage over guessing is raised to an inverse polynomial error. It is meant for `g ≥ 2`. -/
public theorem solvedBy_amplified {g : ℕ} (h : SolvedBy k (fun n => 1 / 2 + 1 / (poly g n : ℕ)) (decision L)) (e : ℕ) :
    SolvedBy k (fun n => 1 - 1 / (poly e n : ℕ)) (decision L) :=
  (h.vote e).clock

/-! ## Inclusions -/

/-- P ⊆ BPP. -/
public theorem P_subset_BPP : Machine.P ⊆ Machine.BPP := fun _ h => SolvedBy.mono h fun _ => by norm_num

/-- BPP ⊆ BQP. -/
public theorem BPP_subset_BQP : Machine.BPP ⊆ Machine.BQP := fun _ h => SolvedBy.quantum h

/-- Polynomial time lies in polynomial space, for the same programs and the same error. -/
public theorem polyTime_subset_polySpace : PolyTime k p ⊆ PolySpace k p := fun _ h => SolvedBy.inSpace h

/-- P ⊆ PSPACE. -/
public theorem P_subset_PSPACE : Machine.P ⊆ Machine.PSPACE := polyTime_subset_polySpace

end Crypto.Complexity
