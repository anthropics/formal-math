/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Sampler
import QL.Named.Gates
import QL.P01.Part1.Written.RegevCalls
import QL.Quantum.Long.Closings.Prints

/-! # Paper 1, Appendix B: the programs that write the circuits of Proposition B.2 -/

namespace QL

/-- The program that writes the circuits of Proposition B.2, with its constant; `table` holds words over the set of
gates for the gates of the machine. -/
def regevWriter (table : BinaryTree) : Tape.Source × ℕ from @regev_circuit table
/-- Proposition B.2, with the circuit of Construction B.1. -/
theorem regevCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    RegevCircuit 𝒢 (regevWriter table).1.det (regevWriter table).2 := by named

/-- The host that writes the whole circuit for a circuit `𝒞` that a given program writes, with its constant. -/
def regevCompleter (table : BinaryTree) : Tape.Source × ℕ from @regev_whole table
/-- The text after Construction B.1, last clause. -/
theorem regevWhole_named : GateSet.OverElementary fun 𝒢 table =>
    RegevWhole 𝒢 (regevCompleter table).1.detWith (regevCompleter table).2 := by named

end QL

#named
