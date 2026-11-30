/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Named.Gates
import QL.P01.Ball.Wide
import QL.Named.Library.Circuits

/-! # Paper 1, Section 28: the program that writes the circuits of Proposition 28.4 -/

namespace QL

/-- The program that writes the circuits of Proposition 28.4, with its constant; `table` holds words over the set of
gates for the gates of the machine. -/
def wideWriter (table : BinaryTree) : Tape.Source × ℕ from @wide_circuit table

/-- Proposition 28.4, of the named program. -/
theorem wideCircuit_named : GateSet.OverElementary fun 𝒢 table =>
    WideCircuit 𝒢 (wideWriter table).1.det (wideWriter table).2 := by named

/-- Proposition 28.4, the form through which `WideCircuit`, 26.1 (b) and 38.3 (c) are proved. -/
theorem wideStaged_named : WideStaged := Ball.samples_staged

end QL

#named
