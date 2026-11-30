/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P01.Four.Given
import QL.P01.StabCalls
import QL.Named.Library.Circuits

/-! # Paper 1, Proposition 32.15, Theorems 32.16 and 37.13: the programs that write the circuits -/

namespace QL.Stab

/-- The program that writes the circuits, with its constant; `table` holds words over the set of gates for the gates of
the machine (`GateSet.OverElementary`). -/
def stabilizerWriter (table : BinaryTree) : Tape.Source × ℕ from @stabilizer_circuit table

/-- Theorem 32.16. -/
theorem stabilizerCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    StabilizerCircuit 𝒢 (stabilizerWriter table).1.det (stabilizerWriter table).2 := by named

@[inherit_doc stabilizerWriter] def findWriter (table : BinaryTree) : Tape.Source × ℕ from @find_written table

/-- Proposition 32.15. -/
theorem findCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    FindCircuit 𝒢 (findWriter table).1.det (findWriter table).2 := by named

end QL.Stab

namespace QL.Four

@[inherit_doc Stab.stabilizerWriter] def stabilizerWriter (table : BinaryTree) : Tape.Source × ℕ from
    @stabilizer_circuit table

/-- Theorem 37.13. -/
theorem stabilizerCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    @StabilizerCircuit _ .printed 𝒢 (stabilizerWriter table).1.det (stabilizerWriter table).2 := by named

@[inherit_doc Stab.stabilizerWriter] def shiftsWriter (table : BinaryTree) : Tape.Source × ℕ from @shifts_circuit table

/-- After the proof of Theorem 37.13: the circuit with phase shifts for the gate of order `16`. -/
theorem shiftsCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    @StabilizerCircuit _ .compiled 𝒢 (shiftsWriter table).1.det (shiftsWriter table).2 := by named

end QL.Four

#named
