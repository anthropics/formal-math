/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartOne
import QL.Minimal.Executes
import QL.Minimal.Units

/-! # Paper 1, Theorem 5.2: the minimal statements, of a named program -/

namespace QL.Minimal.IntegralLattice

open IntLat

/-- The program that runs the circuit of Theorem 5.2 on tables of words. -/
def unitFinder : Named.Triple Long.Source from exists_unitsOnTables

/-- Beside paper 1: Theorem 5.2 on tables of words. -/
theorem units_named : UnitsOnTables unitFinder.1.prog unitFinder.C unitFinder.e := by named

/-- The program: `unitFinder`, as a solver. It serves both statements. -/
def summandFinder : QuantumProgram := unitFinder.1.prog.withCoin

/-- The constant `c` in the time `2^(c ⌊lg (rank · bound)⌋²) β^c`. -/
def summandFinderExponent : ℕ := total [unitFinder.C, 112]

/-- The exponent in the length of the output. -/
def summandFinderDegree : ℕ := unitFinder.e

/-- `UnitVectorsTheorem`, of the named program and constants. -/
theorem summandFinder_solves_unitVectors : ∀ rank ≥ 1, ∀ bound ≥ 2, ∀ entryWords,
    summandFinder.SolvesEveryInstance (unitVectorsFromDualVectors rank bound entryWords summandFinderDegree)
      (told := [rank, entryWords]) (time := 2 ^ (summandFinderExponent * (rank * bound).log2 ^ 2) *
        inputBits rank entryWords ^ summandFinderExponent) := by
  named units_named using solves_unitVectors

/-- `SummandsTheorem`, of the named program and constants. -/
theorem summandFinder_solves_summands : ∀ rank ≥ 1, ∀ bound ≥ 2, ∀ entryWords,
    summandFinder.SolvesEveryInstance (summandsFromDualVectors rank bound entryWords summandFinderDegree)
      (told := [rank, entryWords]) (time := 2 ^ (summandFinderExponent * (rank * bound).log2 ^ 2) *
        inputBits rank entryWords ^ summandFinderExponent) := by
  named units_named using solves_summands

/-- The program is the text of `unitFinder`, which executes the circuit of Theorem 5.2 (`units_named`). -/
theorem summandFinder_executes : SameText summandFinder unitFinder.1.prog := by
  rw [summandFinder]
  generalize unitFinder.1 = x
  exact sameText_silence _

/-- Beside paper 1, a consequence of Theorem 5.2; the program is `summandFinder`. -/
theorem unitVectors_named : UnitVectorsTheorem := ⟨_, _, _, summandFinder_solves_unitVectors⟩

/-- Beside paper 1, a consequence of Theorem 5.2; the program is `summandFinder`. -/
theorem summands_named : SummandsTheorem := ⟨_, _, _, summandFinder_solves_summands⟩

end QL.Minimal.IntegralLattice

#named
