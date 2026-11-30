/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Scripts
public import PaperDetails.P03.Copies

/-! TRUSTED. Circuits that are built from a given circuit as printed. -/

public section

namespace QL.Common

variable {G : Type} [Gates G] [Gates.Matrices G]

/-- With copies of `V` the template is a circuit of the construction `B`, with `a` input and `o` output qubits. -/
@[expose] def Template.Builds (S : Template G) (V : QuantumCircuit G) (B : Construction) (a o : ℕ) : Prop :=
  ∃ 𝓢 : Socket a o, B V.socket 𝓢 ∧ S.Carries V 𝓢

/-- `U` is a circuit of the construction `B`, written out with copies of `V`; the template serves for every circuit with
as many input and output qubits as `V`. -/
@[expose] def QuantumCircuit.Made (U : QuantumCircuit G) (B : Construction) (V : QuantumCircuit G) : Prop :=
  V.WellFormed ∧ ∃ S Z, P03.Copied S V U Z ∧ S.Implements V U.law ∧
    ∀ V' : QuantumCircuit G, V'.WellFormed → V'.inputQubits = V.inputQubits → V'.outputQubits = V.outputQubits →
      S.Builds V' B U.inputQubits U.outputQubits

end QL.Common
