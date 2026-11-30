/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Languages.Chance
public import ConsistencyDefs.Circuits
import CryptoConsistency.CircuitToMachine.Program
import CryptoConsistency.Coins.Qubits
import CryptoConsistency.MachineToCircuit.Family
import CryptoConsistency.UniformFamilies
import Crypto.Words.PolyBd

/-! # Polynomial time on the machine with qubits is BQP

A program is simulated by a uniform family of circuits, and a uniform family is run by a program. -/

namespace Crypto.Complexity

/-- What is won in polynomial time is decided as well by a uniform family. -/
public theorem WonBy.exists_family {k p K} (h : WonBy k p (decision K)) : ∃ C, TM2.Uniform C ∧
    (∀ n, 0 < (C n).width) ∧ ∀ x : List Bool, p x.length ≤ (C x.length).outProb x (verdictBit K x) :=
  have ⟨P, c, good⟩ := h.closed
  (MachineToCircuit.exists_family P .var (.poly c) (.const 1)).imp fun _ ⟨uniform, wide, le⟩ =>
    ⟨uniform, wide, fun x => (good x).trans (le rfl le_rfl _)⟩

/-- A language is in BQP if and only if a program without oracles halts in polynomial time, mostly with the verdict. -/
public theorem TM2.mem_BQP_iff {L : Language Bool} : L ∈ TM2.BQP ↔ ∃ (Q : Prog Empty Empty) (d : ℕ),
    (∀ n, Q.Within .empty [n] 0 (poly d n)) ∧
      ∀ x : List Bool, 2 / 3 ≤ Machine.outProb Q (poly d x.length) x (verdictBit L x) := by
  simp only [verdictBit_eq]
  refine ⟨fun ⟨C, _, uniform, _, good⟩ => ?_, fun ⟨Q, d, _, good⟩ => ?_⟩
  · obtain ⟨Q, d, time, same⟩ := uniform.exists_decider
    exact ⟨Q, d, time, fun x => same .. ▸ good x⟩
  · obtain ⟨C, uniform, -, le⟩ := MachineToCircuit.exists_family Q .var (.poly d) (.const 1)
    obtain ⟨c, small⟩ := uniform.exists_size_le
    exact ⟨C, c, uniform, small, fun x => (good x).trans (le rfl le_rfl _)⟩

end Crypto.Complexity
