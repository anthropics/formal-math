/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.List.Defs

/-! The executions of a procedure as lists of events. -/

@[expose] public section

namespace QL

variable {E α σ : Type}

/-- The executions of a procedure: `B es (some a)` if one shows the events `es`, the first one first, and returns `a`;
`B es none` if `es` are the events of an initial part of one, or of a whole one. -/
abbrev Behavior (E α : Type) : Type := List E → Option α → Prop

/-- The rounds of a loop from the state `s` on, if a round from `s` behaves as `B s`. -/
inductive Behavior.Rounds (B : σ → Behavior E (σ ⊕ α)) : σ → Behavior E α
  | within {s es} : B s es none → Rounds B s es none
  | last {s es a} : B s es (some (.inr a)) → Rounds B s es (some a)
  | ended {s es a} : B s es (some (.inr a)) → Rounds B s es none
  | more {s es s' es' o} : B s es (some (.inl s')) → Rounds B s' es' o → Rounds B s (es ++ es') o

end QL
