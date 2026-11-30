/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Sim.Tree

/-! # Programs whose table is computed

Every program has a table; the proof of `Tabled` says how it is computed. -/

public section

namespace QL.ProgramTable

open Crypto

variable {Ω : Type}

/-- The table of `A` is at hand. For a long program it is computed from a short description. -/
class Tabled (num : Ω → ℕ) (A : Prog Ω Empty) : Prop where
  poly (Γ : Ctx) : Poly Γ fun _ => table num A

/-- The table of any program, as a constant. -/
instance (priority := low) Tabled.const (num : Ω → ℕ) (A : Prog Ω Empty) : Tabled num A := ⟨fun _ => .const _⟩

end QL.ProgramTable
