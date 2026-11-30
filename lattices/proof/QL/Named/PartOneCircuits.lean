/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Sampler
import QL.Named.Gates
import QL.P01.Part1.Written.Basic
import QL.P01.Ball.Written
import QL.P01.Part1.Tools.Bases
import QL.P01.Adjoint.Chains.Adapted
import QL.P01.Adjoint.Chains.Gamma
import QL.Quantum.Long.Closings.Rounds
import QLStatement.P01.Lemmas.Five.Numbers
import QLStatement.P01.Lemmas.Five.Rows
import QL.Quantum.Long.Closings.Pile

/-! # Paper 1: the programs that write the circuits of 5.2, 6.3, 27.1 and 27.2; the program of Lemma A.1

The circuits of Corollary 5.3 and Proposition 7.3 are in `QL.Named.PartOne`. -/

namespace QL.IntLat

/-- The programs that write the circuits of Theorem 5.2 and Proposition 6.3, with their constants; `table` holds words
over the set of gates for the gates of the machine (`GateSet.OverElementary`). -/
def unitsWriter (table : BinaryTree) : Tape.Source × ℕ from @units_circuit table

@[inherit_doc unitsWriter] def decoderWriter (table : BinaryTree) : Tape.Source × ℕ from @decoder_circuit table

/-- Theorem 5.2. -/
theorem unitsCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    UnitsCircuit 𝒢 (unitsWriter table).1.det (unitsWriter table).2 := by named

/-- Proposition 6.3. -/
theorem decoderCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    DecoderCircuit 𝒢 (decoderWriter table).1.det (decoderWriter table).2 := by named

/-- The program of Lemma A.1, with its constant. -/
def basisFinder : Machine.Source × ℕ from lem_basis
/-- Lemma A.1. -/
theorem basis_named : LemBasis basisFinder.1.plain basisFinder.2 := by named

/-- The program that writes the circuits of Proposition 27.1, and the exponent. -/
def listWriter (table : BinaryTree) : Tape.Source × ℕ from @list_circuit table
/-- Proposition 27.1. -/
theorem listCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    ListCircuit 𝒢 (listWriter table).1.det (listWriter table).2 := by named

/-- The same for Corollary 27.2. -/
def ballWriter (table : BinaryTree) : Tape.Source × ℕ from @ball_circuit table
/-- Corollary 27.2. -/
theorem ballCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    BallCircuit 𝒢 (ballWriter table).1.det (ballWriter table).2 := by named

end QL.IntLat

#named
