/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P03.Finite.Ends
import QL.Extract.Closed
import QL.Named.Library.Algo
import QL.Named.Library.Closing

/-! # Paper 3, Lemma A.2, of a named program. Nothing is assumed. -/

namespace QL.P03

open Machine

/-- The data of the program and the exponents. -/
def finiteMade : Source × ℕ × ℕ from exists_finiteVersions
/-- P03 Lemma A.2. -/
theorem finiteVersions_named : FiniteVersions finiteMade.1.plain finiteMade.2.1 finiteMade.2.2 := by named

end QL.P03

#named
