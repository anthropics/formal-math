/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Programs

/-! # Paper 1, Part 2: programs with zero error, branch by branch and with a bound for the output -/

@[expose] public section

namespace QL

open Crypto

/-- Told `ps`, `A` finds a `good` output on `input` within `T` steps; the zero word says «failure». -/
structure Finds (A : Prog Empty Empty) (ps : List ℕ) (T : ℕ) (input : List Word) {m : ℕ}
    (good : BitVec m → Prop) : Prop where
  /-- every branch of positive weight outputs the zero word or a good one -/
  never_wrong : ∀ r ∈ runs A ps T input m, r.weight ≠ 0 → r.out = 0 ∨ good r.out
  /-- the output is good with probability at least 1/2 -/
  succeeds : 1 / 2 ≤ outputWeight A ps T input good

/-- `SolvesWithZeroError` with an output of at most `N` bits, the form in which one program executes another. -/
def SolvesWithin {α β : Type} [Enc α] [Enc β] (P : Prog Empty Empty) (κ : ℕ) (x : α) (N : ℝ) (good : β → Prop) : Prop :=
  ∀ input, Gives κ input x → QubitsOn P [κ] input N ∧ ∃ T m : ℕ, T ≤ N ∧ m ≤ N ∧ HaltsOn P [κ] input T ∧
    Finds P [κ] T input fun r : BitVec m => ∃ y, good y ∧ Says r y

end QL
