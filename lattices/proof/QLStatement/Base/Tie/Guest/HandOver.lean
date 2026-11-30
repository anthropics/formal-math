/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Run.Trace

/-! TRUSTED. A program that runs a given quantum algorithm on an input which it has computed. -/

public section

namespace QL

open Crypto Common

/-- In the format of `QuantumTime`: given `x`, the program `P` shows events in `first` (none, unless a statement says
otherwise), and then behaves in every way in which `Q`, told `u = 0`, behaves on `y`. Nothing is said if `Q` behaves in
no way, that is, if some output of `Q` is neither a string of `β` nor the failure. -/
@[expose]
def HandsOver {α γ : Type} [Enc α] [Enc γ] (P : Prog Empty Empty) (x : α) (Q : PolyQuantumProgram) (y : γ)
    (β : Type) [Enc β] (first : List (Sight .empty) → Prop := (· = [])) : Prop :=
  ∀ B : Behavior (Sight .empty) (Option β),
  Q.Behaves 0 y B → ∃ m ≥ 1, Executes .empty ⊤ [(wordsOf x).length] (wordsOf x) P
    (fun l o => ∃ l₁ l₂, l = l₁ ++ l₂ ∧ first l₁ ∧ B l₂ o) (m := m) (orFailure Says)

end QL
