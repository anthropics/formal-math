/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Programs

/-! Oracles with a memory; the oracles for a search problem. -/

@[expose] public section

namespace QL.Common

open Crypto

variable {I : Type} {O : I → Type}

/-- An oracle with a memory: after the queries and answers `l` (the latest first) the answer to `x` has the distribution
`F l x`, as far as it fits. -/
def Recalls [Enc I] [∀ x, Enc (O x)] {W : ℕ}
    (K : AnswerLaw W) (F : List (Σ x, O x) → ∀ x, PMF (O x)) : Prop :=
  ∀ (t : Transcript (oracleAndCoin W)) l, List.Forall₂ (fun e p => IsQuery e.1 p.1 ∧ Holds e.2 p.2) t.base.log l →
    ∀ q x, IsQuery q x → ∀ y : O x, (bitsOf y).length ≤ W → (K t q).toOuterMeasure {a | Holds a y} = F l x y

/-- All oracles, stateless or not, that answer an instance of `A` by a solution with probability at least `p`. Such an
oracle may depend on all that precedes, the coins of the program included; it exists if every instance has a
solution and `p ≤ 1`. -/
def Search.spec (A : Search I O) (p : ℝ) : OracleClass I O := fun x => {μ | A.IsInstance x → p ≤ A.wins x μ}

end QL.Common
