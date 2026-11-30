/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P01.Sharp.WrittenStates
import QL.Named.Library.Circuits

/-! # Paper 1, Lemmas 32.2, 34.2, 37.10 and Theorem 34.3: the programs that write the circuits -/

namespace QL.Iso

/-- The programs that write the circuits, with their constants; `table` holds words over the set of gates for the gates
of the machine. -/
def solutionsWriter (table : BinaryTree) : Tape.Source × ℕ from @solutions_circuit table

@[inherit_doc solutionsWriter] def systemWriter (table : BinaryTree) : Tape.Source × ℕ from @system_circuit table

@[inherit_doc solutionsWriter] def gaussianWriter (table : BinaryTree) : Tape.Source × ℕ from @gaussian_circuit table

@[inherit_doc solutionsWriter] def copyWriter (table : BinaryTree) : Tape.Source × ℕ from @copy_circuit table

/-- Lemma 32.2. -/
theorem solutionsCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    SolutionsCircuit 𝒢 (solutionsWriter table).1.det (solutionsWriter table).2 := by named

/-- Lemma 37.10. -/
theorem systemCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    SystemCircuit 𝒢 (systemWriter table).1.det (systemWriter table).2 := by named

/-- Lemma 34.2. -/
theorem gaussianCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    GaussianCircuit 𝒢 (gaussianWriter table).1.det (gaussianWriter table).2 := by named

/-- Theorem 34.3. -/
theorem copyCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    CopyCircuit 𝒢 (copyWriter table).1.det (copyWriter table).2 := by named

end QL.Iso

#named
