/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Objects

/-! TRUSTED. The form of the circuits of Lemma 19.4 of paper 2, which is Lemma 2.4 of paper 3. -/

public section

namespace QL.P02

open Common

variable {G : Type} [Gates G] [Gates.Matrices G]

/-- The gate `g` has the matrix of the gate `γ` of the machine. -/
@[expose] def Equals (g : G) (γ : Crypto.Gate) : Prop := Gates.HasMatrix g γ.mat

/-- There are `j` registers; the given circuit is applied `j` times, never its inverse, once to each register; the other
steps are NOT, controlled NOT and Toffoli gates. -/
structure Chained (S : Template G) (j : ℕ) : Prop where
  regs : S.registerCount = j
  directions : S.directions = .replicate j false
  once : S.Once
  classical : ∀ s ∈ S.steps, match s with
    | .gate g => Equals g.gate .x ∨ Equals g.gate .cnot ∨ Equals g.gate .ccx
    | .call .. => True
    | _ => False

end QL.P02
