/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDetails.Common.Gates

/-! Quantum polynomial time; quantum programs without oracle. -/

@[expose] public section

namespace QL.Cryptography

open Crypto

/-- The law of the output of a well-formed quantum circuit all of whose qubits start in the state `|0⟩`. -/
noncomputable def outcome {G : Type} [Gates G] [Gates.Matrices G] (C : Common.QuantumCircuit G) : PMF (List Bool) :=
  (C.law fun _ => false).map List.ofFn

variable {ι : Type} {α β : ι → Type} [∀ i, Enc (α i)] [∀ i, Enc (β i)]

/-- A quantum polynomial-time algorithm whose output on `x i` has the law `K i`: in polynomial time, a circuit over the
gates of the machine is written from `x i`, and the output is computed from `x i` and the outcome of its run. -/
def QPT (x : ∀ i, α i) (K : ∀ i, PMF (β i)) : Prop :=
  ∃ (C : ι → Common.QuantumCircuit Gate) (out : ∀ i, List Bool → β i), FP x C ∧
    (∀ i, (C i).WellFormed ∧ K i = (outcome (C i)).map (out i)) ∧
    FP (ι := Σ i, {y // y ∈ (outcome (C i)).support}) (fun p => (x p.1, p.2.1)) fun p => out p.1 p.2.1

end QL.Cryptography

/-- Quantum programs without oracle. -/
abbrev QL.Common.PolyQuantumProgram : Type 1 := QL.Common.Bounded Empty
