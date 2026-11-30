/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Cited.MP12.SearchEnd
import QL.Extract.Closed
import QL.Named.Library.Errors

/-! # [MP12] Theorem 3.1, of a named program -/

namespace QL.MP12

/-- The data of the program. -/
def made : Common.MadeAfter from exists_searchToDecision

/-- [MP12] Theorem 3.1 for `q = 2^e`. Nothing is assumed. -/
theorem searchToDecision : SearchToDecision made.oalg := by named

end QL.MP12

#named
