/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Sampler
import QL.Named.Gates
import QL.P01.Four.Groups.Given
import QL.P01.SharpEnds.WrittenGroups

/-! # Paper 1, Theorem 36.3, Corollary 36.5, Theorem 37.14: the programs that write the circuits -/

namespace QL.Pair

/-- The programs that write the circuits, with their constants; `table` holds words over the set of gates for the gates
of the machine (`GateSet.OverElementary`). -/
def generatorsWriter (table : BinaryTree) : Tape.Source × ℕ from @generators_circuit table

@[inherit_doc generatorsWriter] def splittingExtender (table : BinaryTree) : Tape.Source × ℕ from @splitting_over table

@[inherit_doc generatorsWriter] def secondWriter (table : BinaryTree) : Tape.Source × ℕ from @second_circuit table

/-- Theorem 36.3. -/
theorem generatorsCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    GeneratorsCircuit 𝒢 (generatorsWriter table).1.det (generatorsWriter table).2 := by named

/-- Corollary 36.5. -/
theorem splittingOver_named : GateSet.OverElementary fun 𝒢 table =>
    SplittingOver 𝒢 (splittingExtender table).1.det (splittingExtender table).2 := by named

/-- Theorem 37.14. -/
theorem secondCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    SecondCircuit 𝒢 (secondWriter table).1.det (secondWriter table).2 := by named

end QL.Pair

#named
