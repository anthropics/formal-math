/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Scripts

/-! TRUSTED. One unitary circuit that applies the gates of the circuit whose description it is given. -/

public section

namespace QL

open Staged

namespace Common

/-- `C` on qubits in the state `|0⟩`, without its measurements: in round `l < N` the gate number `l` is applied, if
there is one, and then the qubits are seen. The output is the content of the output register. -/
@[expose] noncomputable def QuantumCircuit.applied (N : ℕ) (C : QuantumCircuit) : Trial (List Bool) :=
  .born (map (fun _ _ => false) ⨾ iter (S := fun _ => Fin (C.inputQubits + C.outputQubits + C.otherQubits) → Bool)
    (fun l => step ((circuitOperator C.gates[l]?.toList).submatrix .ofFnLE .ofFnLE) ⨾ holdsBits id) N)
    fun y => .ofFn fun k : Fin C.outputQubits => y ((k.natAdd C.inputQubits).castAdd C.otherQubits)

/-- The universal circuit: ONE unitary circuit which, for every `C` with `ok C`, carries out all gates of `C` when its
input register holds the description of `C`; its output register spells the outcome. It makes no call. -/
@[expose] def applying (ok : QuantumCircuit → Prop) : Construction := fun _ _ 𝓢₀ a o 𝓢 => ∃ N,
  (∀ C, ok C → C.gates.length ≤ N ∧ (bitsOf C).length ≤ a ∧ ∀ y : List Bool, y.length = C.outputQubits →
    (bitsOf y).length < o) ∧ 𝓢.ImplementsOn (W := 𝓢₀.W) (fun (C : Subtype ok) k => (bitsOf C.1).getD k false)
    (fun C => (Caller.of (C.1.applied N)).map fun y k => (true :: bitsOf y).getD k false) fun _ => 𝓢.zero

end Common

end QL
