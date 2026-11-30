/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P03.Invert.Relations
import QL.P03.Invert.ThreeRuns
import QL.P03.Levels.Ends
import QL.P03.Sivp.Lemmas
import QL.Extract.Closed
import QL.Named.Library.Reductions

/-! # Paper 3, Part 2: the lemmas on computed objects, of named programs; Lemma 19.2 (a)

Nothing is assumed. -/

namespace QL.P03

open QL.Common Machine

/-- Lemma B.1: the data of the program and the exponent. -/
def rootFinder : Source × ℕ from exists_squareRoots
/-- P03 Lemma B.1. -/
theorem squareRoots_named : SquareRoots rootFinder.1.plain rootFinder.2 := by named

/-- Lemma 15.5: the data of the program and the exponent. -/
def chainFinder : Source × ℕ from exists_chains
/-- P03 Lemma 15.5. -/
theorem chains_named : Chains chainFinder.1.plain chainFinder.2 := by named

/-- Proposition 15.6: the data of the program and the exponent. -/
def overFinder : Source × ℕ from exists_overForPowers
/-- P03 Proposition 15.6. -/
theorem overForPowers_named : OverForPowers overFinder.1.plain overFinder.2 := by named

/-- Remark 18.7: the data of the program and the exponent. -/
def modFinder : Source × ℕ from exists_overForModuli
/-- P03 Remark 18.7, first sentence. -/
theorem overForModuli_named : OverForModuli modFinder.1.plain modFinder.2 := by named

/-- Remark 15.3: the data of the program. -/
def viaRoot : Made from exists_notFullRank
/-- P03 Remark 15.3; its hypothesis can be satisfied. -/
theorem notFullRank_named : NotFullRank viaRoot.oalg ∧ TransferExists := by named using fun h => ⟨h, transferExists⟩

/-- P03 Lemma 19.2 (a). -/
theorem bestOfRuns_named : BestOfRuns := bestOfRuns

end QL.P03

#named
