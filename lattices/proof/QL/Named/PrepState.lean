/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Sampler
import QL.Named.Gates
import QL.Named.Library.Quantum
import QL.P01.Part1.Written.PrepState
import QL.P01.Part1.Written.Reversible

/-! # Paper 1, Part 1: the programs that write the circuits of Proposition 3.8 and Fact A.10 (a) -/

namespace QL

open Crypto IntLat Common

/-- The program that writes the circuits of Proposition 3.8, with its constant; `table` holds words over the set of
gates for the gates of the machine. -/
def prepWriter (table : BinaryTree) : Tape.Source × ℕ from @prep_circuit table

/-- Proposition 3.8. -/
theorem prepCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    PrepCircuit 𝒢 (prepWriter table).1.det (prepWriter table).2 := by named

/-- The same for the first assertion of Fact A.10 (a) … -/
def reversibleWriter (table : BinaryTree) : Tape.Source × ℕ from @reversible_circuit table

/-- Fact A.10 (a), first assertion. -/
theorem reversibleCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    ReversibleCircuit 𝒢 (reversibleWriter table).1.det (reversibleWriter table).2 := by named

/-- … and for the second one. -/
def inPlaceWriter (table : BinaryTree) : Tape.Source × ℕ from @inPlace_circuit table

/-- Fact A.10 (a), second assertion. -/
theorem inPlaceCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    InPlaceCircuit 𝒢 (inPlaceWriter table).1.det (inPlaceWriter table).2 := by named

/-- The program that writes the first circuit as a list of NOT, controlled-NOT and Toffoli gates. -/
def gatesWriter : Tape.Source × ℕ from reversible_gates

/-- Fact A.10 (a), first assertion, as a list of gates. -/
theorem reversibleGates_named : ReversibleGates gatesWriter.1.det gatesWriter.2 := by named

end QL

#named
