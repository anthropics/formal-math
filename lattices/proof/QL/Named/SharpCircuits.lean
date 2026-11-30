/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Sampler
import QL.Named.Gates
import QL.Named.Library.Quantum
import QL.P01.Sharp.Circuit.Written

/-! # Paper 1, Propositions 38.1, 38.2 (a): the programs that write the circuits -/

namespace QL.Iso

/-- The programs that write the circuits of Proposition 38.1 (a), (b), with their constants;
`table` holds words over the set of gates for the gates of the machine
(`GateSet.OverElementary`). -/
def sharpListWriter (table : BinaryTree) : Tape.Source × ℕ from @sharpList_circuit table

@[inherit_doc sharpListWriter] def sharpBallWriter (table : BinaryTree) : Tape.Source × ℕ from @sharpBall_circuit table

/-- Proposition 38.1, part (a). -/
theorem sharpListCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    SharpListCircuit 𝒢 (sharpListWriter table).1.det (sharpListWriter table).2 := by named

/-- Proposition 38.1, part (b). -/
theorem sharpBallCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    SharpBallCircuit 𝒢 (sharpBallWriter table).1.det (sharpBallWriter table).2 := by named

/-- The program that writes the circuit of Proposition 38.2 (a), the program that lists its uniform part, and their
constant. -/
def sharpSamplesWriter (table : BinaryTree) : Tape.Source × Tape.Source × ℕ from @sharpSamples_circuit table
/-- Proposition 38.2, part (a), the circuit. -/
theorem sharpSamplesCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    SharpSamplesCircuit 𝒢 (sharpSamplesWriter table).1.det
      (sharpSamplesWriter table).2.2 (sharpSamplesWriter table).2.1.det := by named

end QL.Iso

#named
