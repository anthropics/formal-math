/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P01.Part1.States
import QL.P01.Part1.Lemmas
import QLStatement.P01.Text.One.Lists
import QLStatement.P01.Forms.WithOracle
import QLStatement.P01.Text.Apply.Exchange
import QL.Named.Library.Circuits

/-! # Paper 1: the programs that write the unitary circuits of Fact A.10 (b) and Lemma A.11; the programs of Sections 2
and 3 -/

namespace QL

/-- The programs that write the circuits, with their constants; `table` holds words over the set of gates for the gates
of the machine (`GateSet.OverElementary`). -/
def rotationWriter (table : BinaryTree) : Tape.Source × ℕ from @rotation_circuit table

@[inherit_doc rotationWriter] def phaseWriter (table : BinaryTree) : Tape.Source × ℕ from @phase_circuit table

@[inherit_doc rotationWriter] def shiftWriter (table : BinaryTree) : Tape.Source × ℕ from @shift_circuit table

@[inherit_doc rotationWriter] def superpositionWriter (table : BinaryTree) : Tape.Source × ℕ from
    @superposition_circuit table

/-- Fact A.10 (b), the rotation of a qubit. -/
theorem rotationCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    RotationCircuit 𝒢 (rotationWriter table).1.det (rotationWriter table).2 := by named

/-- Fact A.10 (b), the phase shift on the state `|1⟩` of a qubit. -/
theorem phaseCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    PhaseCircuit 𝒢 (phaseWriter table).1.det (phaseWriter table).2 := by named

/-- Fact A.10 (b), the phase shift of `|k⟩`. -/
theorem shiftCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    ShiftCircuit 𝒢 (shiftWriter table).1.det (shiftWriter table).2 := by named

/-- Lemma A.11. -/
theorem superpositionCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    SuperpositionCircuit 𝒢 (superpositionWriter table).1.det (superpositionWriter table).2 := by named

namespace Sieve

/-- The program for products and inverses in `Γ`, and the exponent. -/
def gammaMultiplier : Machine.Source × ℕ from gamma_products

/-- After Lemma 2.5. -/
theorem products_named : GammaProducts gammaMultiplier.1.plain gammaMultiplier.2 := by named

/-- The same for `(B_Y, T_Y)`. -/
def tupleSplitter : Machine.Source × ℕ from tuple_form

/-- Lemma 3.3. -/
theorem tupleForm_named : TupleForm tupleSplitter.1.plain tupleSplitter.2 := by named

end Sieve

end QL

#named
