/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.PartOne
import QL.Minimal.Executes
import QL.Minimal.Rotation
import QL.Minimal.Tables

/-! # Paper 1, Theorem 1.1: the minimal statement, of a named program -/

namespace QL.Minimal

open IntLat

/-- The algorithm of Theorem 1.1 on tables of words. -/
def tableRotator : Named.Triple Long.Resumed from exists_rotationsOnTables

/-- Beside paper 1: Theorem 1.1 on tables of words. -/
theorem tableRotator_named :
    RotationsOnTables tableRotator.1.prog (TT (tableRotator.C + 81)) tableRotator.e := by
  named using fun h => h _ (allows_TT le_rfl)

/-- The program: `tableRotator`, as a solver. -/
def basisFinder : QuantumProgram := tableRotator.1.prog.withCoin

/-- The constant `c` in the time `2^(c ⌊lg rank⌋²) β^c`. -/
def basisFinderExponent : ℕ := total [tableRotator.C, 81, 64]

/-- The exponent in the length of the output. -/
def basisFinderDegree : ℕ := tableRotator.e

/-- `RotationTheorem`, of the named program and constants. -/
theorem basisFinder_solves : ∀ rank ≥ 1, ∀ entryWords ≥ 1,
    basisFinder.SolvesEveryInstance (orthonormalBasisOfRotation rank entryWords basisFinderDegree)
      (told := [rank, entryWords])
      (time := 2 ^ (basisFinderExponent * rank.log2 ^ 2) * squareBits rank entryWords ^ basisFinderExponent) := by
  named tableRotator_named using fun h => solves_of_rotationsOnTables (C := _ + 81) h fun _ _ _ _ => le_rfl

/-- The program is the text of `tableRotator`, which executes the algorithm of Theorem 1.1 (`tableRotator_named`). -/
theorem basisFinder_executes : SameText basisFinder tableRotator.1.prog := by
  rw [basisFinder]
  generalize tableRotator.1 = x
  exact sameText_silence _

/-- A consequence of Theorem 1.1, whose full form is `IntLat.ThmRotations` (`copies_named`). -/
theorem rotationTheorem : RotationTheorem := ⟨_, _, _, basisFinder_solves⟩

end QL.Minimal

#named
