/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization.

Zeta23/XiPrime/PrimeSide/Final.lean — ξ′ prime side: discharge of the named input
PPInput by Zeta23/XiPrime/PrimeSide/PP.lean (prop_PP_c', KPP), and the input-free
forms of the producer theorems; also the flat-window wiring to XiPrime/Window.
-/
import Zeta23.XiPrime.PrimeSide.PP
import Zeta23.XiPrime.PrimeSide.Moments
import Zeta23.XiPrime.Window.FlatAdm
import Zeta23.XiPrime.PrimeSide.PPUpper
import Zeta23.XiPrime.Window.Quartic
import Zeta23.XiPrime.QuarticWindow.Family

noncomputable section

open Real Filter Topology MeasureTheory Set

namespace Zeta23
namespace XiPrime

open PrimeSide

/-- **[prop:PP] for P_c holds** (Zeta23/XiPrime/PrimeSide/PP.lean). -/
theorem ppInput_of_PP : PPInput := fun C cϱ hMV hC =>
  ⟨KPP C cϱ, fun p F c hF hT hc1 => by
    unfold sumW2g sumSqDivW sumSqW S1
    exact prop_PP_c' hMV hC.le hF hT c hc1⟩

end XiPrime
end Zeta23
