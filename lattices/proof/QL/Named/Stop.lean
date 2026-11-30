/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import QL.P01.Claims.Programs.Performed
import QLStatement.P01.Ends
import QL.Named.Sampler
import QL.Named.Shared.Filtration

/-! # The data read off Corollary 9.9, which all named programs of Part 2 share -/

namespace QL

extract exists_budgeted

/-- What is read off the proof of Corollary 9.9. -/
abbrev StopData : Type := type_of% exists_budgeted.xdata

/-- The data for the sampler of Corollary 1.5. -/
def paperData : StopData from exists_budgeted
/-- AUXILIARY, for `ModuleLattices.all_named`. -/
theorem paperData_spec : ∃ stop T, Budgeted.By stop T paperData := by named

/-- The program of the machine and its bounds. -/
def QuasiProg.quasi (x : QuasiProg) : ModuleLattices.End.Quasi := ⟨x.prog, x.steps, x.K, x.d, x.c⟩

end QL

#named
