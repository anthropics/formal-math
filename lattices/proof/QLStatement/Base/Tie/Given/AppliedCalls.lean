/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Templates

/-! TRUSTED. A unitary circuit that consists of gates and of copies of a given circuit, applies a printed circuit to a
register and leaves its other qubits in `|0⟩`. -/

public section

namespace QL.Common

variable {G G' X : Type} [Gates G] [Gates G'] [Gates.Matrices G] [Gates.Matrices G'] {S : X → Type}

/-- With copies of `C` and with `input x` on its first `a` qubits, the template carries out `U x`. At the beginning and
at the end the next qubits hold `bits s` for the basis state `s`, the further ones are in the state `|0⟩`, and the
qubits of `C` outside its input and output hold `held s`. -/
@[expose] def Template.Applies (T : Template G') (a : ℕ) (C : QuantumCircuit G) (input : X → List Bool)
    (U : ∀ x, Staged (S x) (S x)) (bits : ∀ {x}, S x → List Bool) (held : ∀ {x}, S x → BitVec C.otherQubits) : Prop :=
  let place (p : Σ x, S x) := some (word T.qubits ((input p.1).takeD a false ++ bits p.2), fun _ => held p.2)
  T.WellFormed C.inputQubits C.outputQubits ∧ T.Plain ∧ T.Reads a ∧ T.registerCount = 1 ∧ a ≤ T.qubits ∧
    (∀ x (s : S x), (input x).length ≤ a ∧ a + (bits s).length ≤ T.qubits) ∧
    Compiles (hardware G' C T.qubits T.registerCount) T.steps U place place

end QL.Common
