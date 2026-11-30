/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Machine.Run
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! TRUSTED. Paper 3: sizes, and circuits that solve the instances of a size. -/

public section

namespace QL.P03

open QL.Common Real Matrix

variable {G : Type} [Gates G] [Gates.Matrices G]

/-- `V` is a circuit without advice that solves the instances of `A` of size at most `b` with probability at least
`2/3`. -/
@[expose]
def SolvesUpTo {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (V : QuantumCircuit G) (A : Search I O)
    (b : ℕ) : Prop :=
  V.WellFormed ∧ ∀ x, A.IsInstance x → bitSize x ≤ b → 2 / 3 ≤ A.wins x (V.solver x)

end QL.P03
