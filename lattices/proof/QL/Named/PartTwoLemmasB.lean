/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.Lemmas.Below
import QL.P01.Claims.Programs.WithOracle
import QL.Quantum.Uniform.Tactic.Basic
import QL.Extract.Closed
import QL.Named.Library.Algo
import QL.Named.Library.Closing

/-! # Paper 1, Section 11: Lemma 11.6 (a) and GapSVP (text after Theorem B), of named programs -/

namespace QL.ModuleLattices

/-- The program of Lemma 11.6 (a), with its constant. -/
def comparer : Machine.Source × ℕ from exists_compares
/-- Lemma 11.6 (a) -/
theorem compares_named : Compares comparer.1.plain comparer.2 := by named

/-- The program for GapSVP with a filtration oracle, with its exponent. -/
def gapDecider : Tape.Source × ℕ from exists_gapWithOracle
/-- Text after Theorem B: GapSVP within the factor √(kn). -/
theorem gapWithOracle_named : GapWithOracle gapDecider.1.oracle gapDecider.2 := by named

/-- The program for GapSVP in rank one, with its constant. -/
def gapTester : Machine.Source × ℕ from exists_gapRankOne
/-- Text after Theorem B: the same for `k = 1`, in classical polynomial time. -/
theorem gapRankOne_named : GapRankOne gapTester.1.plain gapTester.2 := by named

end QL.ModuleLattices

#named
