/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Probability
public import QL.Circuit.Wiring.Formed
public import QL.Circuit.Wiring.Outputs
public meta import Lean.Elab.Tactic.Simp
public import QL.Comb.List.Blocks
public import QL.Comb.Digits

/-! # The last outputs of a Boolean circuit -/

public section

namespace QL.BoolCircuit

open Circuit

/-- The outputs of `C` after the first `n`. -/
@[expose] def right (C : BoolCircuit) (n : ℕ) : BoolCircuit := { C with outputs := C.outputs.drop n }

end QL.BoolCircuit

namespace QL.Circuit
export BoolCircuit (right)
end QL.Circuit

namespace QL

open Circuit

namespace BoolCircuit

variable {C : BoolCircuit} {k : ℕ}
  {x : List Bool}

theorem eval_right : (C.right k).eval x = (C.eval x).drop k := List.map_drop ..

end BoolCircuit

end QL
