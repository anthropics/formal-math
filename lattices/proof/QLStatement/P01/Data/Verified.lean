/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Machine.Run

/-! TRUSTED. Outputs of a quantum algorithm that are verified classically (Corollary 9.11 (b) of paper 1). -/

public section

namespace QL

open Crypto

variable {α β : Type} [Enc α] [Enc β]

/-- Given `x` of `β` bits, the deterministic classical program `V` writes the verdict `b` within `(ρ β)^C` steps. It is
not told `ρ`. -/
@[expose] def Rules (V : Prog Empty Empty) (C ρ : ℕ) (x : α) (b : Bool) : Prop :=
  DeterministicTime V x ((ρ * (bitSize x + 2)) ^ C : ℕ) (· = b)

/-- `P` also returns a string of at most `M` bits, not further specified, with which `V` verifies the output; `V` gives
a verdict on every output and string, and accepts no output that is not `good`. -/
structure SolvesVerifiably (P : Prog Empty Empty) (V : Prog Empty Empty) (C κ : ℕ) (x : α) (N : ℝ)
    (M ρ : ℕ) (good : β → Prop) : Prop where
  solves : SolvesWithin P κ x N fun o : β × List Bool => good o.1 ∧ o.2.length ≤ M ∧ Rules V C ρ (x, o) true
  sound : ∀ o : β × List Bool, ∃ b, Rules V C ρ (x, o) b ∧ (b → good o.1)

end QL
