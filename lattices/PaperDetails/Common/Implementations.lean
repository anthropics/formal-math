/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits

/-! Unitary implementations of randomized algorithms. -/

@[expose] public section

namespace QL.Common.QuantumCircuit

variable {G : Type} [Gates G] (C : QuantumCircuit G) [Gates.Matrices G]

/-- `C` is a unitary implementation, on the inputs `x` with `P x`, of an algorithm whose output on `x` has the law `μ x`
(paper 2, Definition 19.1; paper 3, Definition 2.1, first sentence). -/
structure Implements (P : (Fin C.inputQubits → Bool) → Prop) (μ : (Fin C.inputQubits → Bool) →
    PMF (Fin C.outputQubits → Bool)) : Prop where
  wf : C.WellFormed
  unitary : C.Unitary
  law : ∀ x, P x → C.law x = μ x

end QL.Common.QuantumCircuit
