/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDetails.P01.Splitting
public import QLStatement.Base.Tie.Circuit.Written

/-! TRUSTED. Paper 1: the space of a circuit; uniform circuits of bounded size and space. -/

public section

namespace QL

open Crypto

namespace Common.QuantumCircuit

variable {G : Type} [Gates G] (C : QuantumCircuit G)

open Staged in
/-- An operation of the circuit. After a gate the qubits outside the input register, which is only a control, hold what
the gate has left. -/
@[expose] noncomputable def operation [Gates.Matrices G] :
    Placed (C.inputQubits + C.outputQubits + C.otherQubits) G ⊕ Fin (C.inputQubits + C.outputQubits + C.otherQubits) →
    Staged (BitVec (C.inputQubits + C.outputQubits + C.otherQubits))
    (BitVec (C.inputQubits + C.outputQubits + C.otherQubits))
  | .inl g => step (circuitOperator [g]) ⨾ holdsBits fun z (i : Fin (C.outputQubits + C.otherQubits)) =>
    z.getLsbD (C.inputQubits + i)
  | .inr q => Staged.measured fun z => enc z[q]

open Staged in
/-- The circuit is run on the input `x`, operation by operation; the outcome is the content of all qubits. -/
@[expose] noncomputable def measured [Gates.Matrices G] (x : List Bool) :
    Trial (BitVec (C.inputQubits + C.outputQubits + C.otherQubits)) :=
  let run := map (fun _ => C.join x [] 0) ⨾
    iter (S := fun _ => BitVec (C.inputQubits + C.outputQubits + C.otherQubits)) (C.steps[·]?.elim (map id) C.operation)
      C.steps.length
  (Trial.born run id).leaving fun z p => z.getLsbD p.2

end Common.QuantumCircuit

/-- As `Uniform`, for a circuit of space at most `s` from the set `among`. -/
@[expose]
def IntLat.UniformIn {α X Y : Type} [Enc α] [Enc X] [Enc Y] (𝒢 : GateSet) (P : Prog Empty Empty) (C r β : ℕ) (p : α)
    (T s : ℝ) (R : X → Trial Y) (output : Y → List Bool := bitsOf) (lengths : Set ℕ := .univ)
    (among : Set (Common.QuantumCircuit 𝒢.Gate) := .univ) : Prop :=
  Nonempty X → ∃ 𝒞 ∈ among, 𝒞.IsUniform P (UnaryNumber.mk r, UnaryNumber.mk β, p) ((β + 2) ^ C) ∧
    𝒞.outputQubits ∈ lengths ∧ 𝒞.size ≤ T ∧ 𝒞.SpaceAtMost s ∧ 𝒞.CarriesOut bitsOf R fun _ => output

end QL
