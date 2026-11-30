/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Cited.BLPRS13.End
import QL.Extract.Closed
import QL.Named.Library.Reductions

/-! # [BLPRS13] Corollary 3.2 and Theorem 4.1, of named programs -/

namespace QL.BLPRS

open Common

/-- The data of the program that writes the map of Corollary 3.2. -/
def switchMade : MadeAfter from exists_modulusSwitching

/-- [BLPRS13] Corollary 3.2. Nothing is assumed. -/
theorem modulusSwitching : ModulusSwitching switchMade.oalg := by named

/-- The data of the program that writes the maps of Theorem 4.1. -/
def binaryMade : MadeAfter from exists_binarySecret

/-- [BLPRS13] Theorem 4.1. Nothing is assumed. -/
theorem binarySecret : BinarySecret binaryMade.oalg := by named

end QL.BLPRS

#named
