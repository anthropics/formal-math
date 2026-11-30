/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits

/-! A quantum circuit as a solver of a promise problem. -/

@[expose] public section

namespace QL.Common.QuantumCircuit

variable {G : Type} [Gates G] (C : QuantumCircuit G) [Gates.Matrices G]

/-- The circuit as a solver of a promise problem: the answer is the first output bit. -/
noncomputable def decider {I : Type} [Enc I] : RandomFunction I fun _ => Bool :=
  asOracle C.law fun _ => List.head?

end QL.Common.QuantumCircuit
