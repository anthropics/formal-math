/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P01.Lemmas.Trusted.Five
import QL.P01.Four.Groups.Remarks
import QL.P01.Lemmas.Trusted.Pairs
import QL.Named.Library.Closing

/-! # Paper 1, Part 5: Lemma 34.6 and the program of Lemma 36.2 -/

namespace QL

/-- Lemma 34.6, for every fixed algorithm in step (ii) of Definition 34.4. -/
theorem Pair.samplesRecovered_named [Pair.Sines] : Pair.SamplesRecovered := Pair.samplesRecovered

/-- The program that computes the numbers of Definition 36.1, and the exponent. -/
def Adjoint.tabulator : Tape.Source × ℕ from Adjoint.parameters
/-- Lemma 36.2 (a), last sentence. -/
theorem Adjoint.parameters_named : Adjoint.Parameters Adjoint.tabulator.1.det Adjoint.tabulator.2 := by named

end QL

#named
