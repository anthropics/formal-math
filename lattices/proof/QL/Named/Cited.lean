/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.Cited.HBD17.End
import QL.Prob.Uniform.Characters
import QL.Analysis.Growth.Asymp
import Mathlib.GroupTheory.SemidirectProduct
import QL.Extract.Closed
import QL.Named.Library.Fields
import QL.Named.Library.Short
import QL.Cited.ALNS20.Closed

/-! # Cited theorems on lattices, of named programs -/

/-! ## Babai's algorithm -/

namespace QL.Bab16

open Iso

/-- The program for string isomorphism on `I × I` and the exponent of its time. -/
def stringSolver : Tape.Source × ℕ from exists_solvesStrings

/-- [Bab16, Theorem 1.1.1], [HBD17, Theorem 1.1], for `I × I` under `Sym(I)`: a classical program. Nothing is
assumed. -/
theorem stringSolver_spec : SolvesStrings stringSolver.1.det stringSolver.2 := by named

end QL.Bab16

/-! ## [ALS21, Theorem 2.23] -/

namespace QL.HSVP

/-- The program that executes the DBKZ algorithm, and the exponent of the number of its calls. -/
def dbkzData : Common.Made × ℕ from exists_dbkzFact

/-- [ALS21, Theorem 2.23]. Nothing is assumed. -/
theorem dbkzData_spec : DbkzFact dbkzData.1.oalg dbkzData.2 := by named

end QL.HSVP

#named
