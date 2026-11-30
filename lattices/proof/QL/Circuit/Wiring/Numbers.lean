/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Wiring
import Mathlib.Data.Rat.Cast.OfScientific

/-! # The size of a circuit -/

public section

namespace QL.Circuit

variable {G : Type} {C : Circuit G}

theorem size_eq : C.size = C.inputs + C.gates.length + C.outputs.length := rfl

end QL.Circuit
