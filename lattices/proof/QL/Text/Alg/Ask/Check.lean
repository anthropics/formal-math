/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Text.Alg.Semantics.Valuation

/-! # Checks that the program does not carry out

A text may check a proposition, such as a bound for the length of a list: nothing is computed, and the executions in
which the proposition fails end there. -/

public section

namespace QL

/-- The query is a proposition. -/
@[expose, reducible] def checkSig : Interface := ⟨Prop, fun _ => Unit⟩

@[instance_reducible] instance : InterfaceCode checkSig := ⟨fun _ => .nil, fun _ => inferInstanceAs (Enc Unit)⟩

/-- A check is passed if the proposition holds. -/
@[expose] def checkAns : AllowedAnswers checkSig := fun p _ => p

end QL
