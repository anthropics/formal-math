/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization; bracketed labels such as [prop:PP] refer to the paper.
-/
import Zeta23.XiPrime.Defs
import Zeta23.PrimeSideB.PPKernel

/-!
# [prop:PP] for a general-coefficient Dirichlet polynomial (ξ′ prime side)

Thin re-export of `Zeta23.PrimeSide.prop_PP_c` / `prop_PP_c'` (`PPKernel.lean`), since
`Zeta23.XiPrime.Pc = Zeta23.PrimeSide.PcDir` definitionally.
-/

noncomputable section

open MeasureTheory Real Set Finset
open scoped BigOperators

namespace Zeta23
namespace XiPrime

open Zeta23.PrimeSide

abbrev wcoef := PrimeSide.wcoef
abbrev KPP := PrimeSide.KPP
abbrev Pc_eq_sum := @PrimeSide.PcDir_eq_sum
abbrev Mform_Pc_Pc := @PrimeSide.Mform_PcDir_PcDir
abbrev prop_PP_c := @PrimeSide.prop_PP_c
abbrev prop_PP_c' := @PrimeSide.prop_PP_c'

end XiPrime
end Zeta23
