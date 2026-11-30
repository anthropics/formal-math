/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Circuit.Wiring.Formed
public import QL.Circuit.Wiring.Outputs
import QL.Comb.List.Basic

/-! # Boolean circuits: the gate `nand`, binary gates, the size -/

public section

namespace QL

open Circuit

namespace BinaryGate

variable {a b : Bool}

@[simp] theorem value_nand : nand.value a b = !(a && b) := by cases a <;> cases b <;> rfl

end BinaryGate

@[simp] theorem Circuit.binary_pair {G α : Type} {d a b : α} {op : G → α → α → α} {g : G} :
    binary d op g [a, b] = op g a b := rfl

namespace BoolCircuit

variable {C : BoolCircuit} {n m : ℕ}

theorem Has.size (h : C.Has n m) : C.size = n + C.card + m := by rw [Circuit.size, h.inputs, h.outs]

end BoolCircuit

end QL
