/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.Exact.Modified
import QL.Extract.Closed
import QL.Named.Library.Algo
import QL.Named.Library.Closing

/-! # Paper 1, Part 3: claims of the running text on programs, of named programs. Nothing is assumed. -/

namespace QL.Part3

/-- The program that computes one lattice `U_S`, and its constant. -/
def modifier : Machine.Source × ℕ from exists_modifier
/-- Text after Construction 24.6. -/
theorem modifies_named : Modifies modifier.1.plain modifier.2 := by named

#named

end QL.Part3
