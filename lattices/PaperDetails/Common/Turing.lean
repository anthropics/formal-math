/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fin.Tuple.Basic

/-! Deterministic multitape Turing machines. -/

@[expose] public section

namespace QL

/-- A deterministic Turing machine with `k` tapes, infinite in both directions, states `Q` and symbols `Option Γ`
(`none` is the blank). In a state it reads the symbols under the heads, writes symbols, moves each head by at most one
cell and enters a new state, or halts with a verdict. `Q` and `Γ` are any types: statements add that they are finite. -/
structure Turing (k : ℕ) (Q Γ : Type) : Type where
  start : Q
  next : Q → (Fin k → Option Γ) → (Q ⊕ Bool) × (Fin k → Option Γ × SignType)

namespace Turing

variable {k : ℕ} {Q Γ : Type} (M : Turing k Q Γ)

/-- A configuration: the state or verdict, and the tapes as seen from the heads (cell `0` is under the head). -/
abbrev Configuration (k : ℕ) (Q Γ : Type) : Type := (Q ⊕ Bool) × (Fin k → ℤ → Option Γ)

/-- One step; a machine that has halted stays. -/
def step : Configuration k Q Γ → Configuration k Q Γ
  | (.inl q, T) => ((M.next q fun i => T i 0).1, fun i z =>
      Function.update (T i) 0 ((M.next q fun i => T i 0).2 i).1 (z + ((M.next q fun i => T i 0).2 i).2))
  | c => c

/-- The tape that holds the string `w` from the head on. -/
def tape (w : List Γ) : ℤ → Option Γ := fun z => if 0 ≤ z then w[z.toNat]? else none

/-- The strings `u` and `v` on the first two tapes; the other tapes are empty. -/
abbrev tapes (u v : List Γ) : Fin (k + 2) → List Γ := Fin.cons u (Fin.cons v fun _ => [])

end Turing

end QL
