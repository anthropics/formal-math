/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartFive
import QL.Minimal.UnitVectorsFromGram

/-! # Paper 1, a consequence of Theorem 31.1: the minimal statement, of a named program -/

namespace QL.Minimal

open Sharp

/-- What is read off the proof: the source of the program and the two exponents. -/
def gramUnitFinderData : Named.Triple Long.Source from exists_gramUnitFinder circuits

/-- The program. It runs the algorithm of `Iso.decomposer` with `ε = 1/3` and writes the columns of its basis as
rows. -/
def gramUnitFinder : QuantumProgram := gramUnitFinderData.1.prog.withCoin

/-- The constant `c` in the time `2^(c ⌊lg rank⌋²) β^c`. -/
def gramUnitFinderExponent : ℕ := gramUnitFinderData.C

/-- The exponent in the length of the output. -/
def gramUnitFinderDegree : ℕ := gramUnitFinderData.e

/-- `UnitVectorsFromGramTheorem`, of the named program and constants. -/
theorem gramUnitFinder_solves : ∀ rank ≥ 1, ∀ entryWords ≥ 1,
    gramUnitFinder.SolvesEveryInstance (unitVectorsFromGramMatrix rank entryWords gramUnitFinderDegree)
      (told := [rank, entryWords]) (time := 2 ^ (gramUnitFinderExponent * rank.log2 ^ 2) *
        gramMatrixBits rank entryWords ^ gramUnitFinderExponent) := by
  obtain ⟨_, good⟩ : ∃ 𝒞, Circuits.Good.By 𝒞 circuits := exists_circuits.xby _ _ _ _ rfl rfl rfl
  named exists_gramUnitFinder _ _ _ good using And.right

/-- The same program executes the algorithm of Theorem 31.1, over the circuits of Part 5. -/
theorem gramUnitFinder_executes : ExecutesGramText gramUnitFinder gramUnitFinderDegree := by
  obtain ⟨_, good⟩ : ∃ 𝒞, Circuits.Good.By 𝒞 circuits := exists_circuits.xby _ _ _ _ rfl rfl rfl
  named exists_gramUnitFinder _ _ _ good using And.left

/-- Beside paper 1, a consequence of Theorem 31.1; the program is `gramUnitFinder`. -/
theorem unitVectorsFromGram_named : UnitVectorsFromGramTheorem := ⟨_, _, _, gramUnitFinder_solves⟩

end QL.Minimal

#named
