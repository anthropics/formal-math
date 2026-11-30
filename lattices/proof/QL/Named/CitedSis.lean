/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Cited.MP13.End
import QL.Extract.Closed
import QL.Named.Library.Reductions

/-! # The cited reduction from SIVP to SIS, of a named program -/

namespace QL.MP13

/-- The program that executes `everyDivisor`, with the exponents of its words and of its time. -/
def made : Common.MadeAfter from exists_reduces

/-- [MP13, Theorem 3.8]. Nothing is assumed. -/
theorem made_named : Reduces made.oalg := by named

end QL.MP13

#named
