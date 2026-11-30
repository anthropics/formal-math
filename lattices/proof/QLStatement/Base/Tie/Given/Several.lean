/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Written

/-! TRUSTED. A circuit that consists of gates and of copies of several given circuits, each copy on qubits of its own,
carries out a printed circuit, with the measurements deferred or among its steps. -/

public section

namespace QL.Common

variable {G G' X Y : Type} [Gates G] [Gates G'] {a o b t r : ℕ}

/-- Unitary circuits with `a` input, `o` output and `w` other qubits each (a circuit may leave qubits idle). -/
structure Several (a o : ℕ) (G : Type) [Gates G] : Type where
  w : ℕ
  gates : ℕ → List (Placed (a + o + w) G)

/-- The circuit with the number `j`. -/
@[expose, reducible] def Several.circuit (𝒰 : Several a o G) (j : ℕ) : QuantumCircuit G :=
  ⟨a, o, 𝒰.w, (𝒰.gates j).map .inl⟩

namespace Template

/-- The register, if the step is a call. -/
@[expose] def Step.register : Step t r G' → Option (Fin r)
  | .call _ _ _ k => some k
  | _ => none

/-- The qubits on which the step acts otherwise than as on controls, if the called circuits are well formed. -/
@[expose] def Step.targets : Step t r G' → Set (Fin t)
  | .gate g => target g
  | .call _ _ outs _ => {q | q ∈ outs}
  | .zero _ q => {q}
  | .swap .. => ∅

/-- The registers of the calls, in turn. -/
@[expose] def registers (T : Template G') : List (Fin T.registerCount) := T.steps.filterMap Step.register

variable [Gates.Matrices G] [Gates.Matrices G'] (𝒰 : Several a o G)

variable (G' t) in
/-- Lists of steps on `t` qubits and `r` registers; a call on the register `k` is a copy of the circuit
`which k`. -/
@[expose] noncomputable def hardwareOf (which : Fin r → ℕ) :
    Hardware (List (Step t r G')) (BitVec t × (Fin r → BitVec 𝒰.w)) :=
  .inOrder (fun s ψ => (s.matrix (𝒰.circuit (s.register.elim 0 which))).mulVec ψ) (·.1)

/-- With `input x` on the first qubits and all other qubits in the state `|0⟩`, the segment `p` carries out `R x`; at
the end the next qubits hold the string `output` for the output, and each qubit outside the registers holds one of the
`remaining` bits or a constant. This is `QuantumCircuit.CarriesOut` for hardware that has registers for given
circuits. -/
@[expose] def Yields [Enc Y] {P : Type} (H : Hardware P (BitVec t × (Fin r → BitVec 𝒰.w))) (p : P)
    (input : X → Fin b → Bool) (R : X → Trial Y) (output : Y → List Bool) : Prop :=
  ∃ final, Compiles H p (fun x => (R x).circuit) (fun x => some (word t (.ofFn (input x.1)), 0)) final ∧
    (∀ x s, ∀ z ∈ final ⟨x, s⟩,
      let y := output ((R x).out s)
      b + y.length ≤ t ∧ ∀ i < y.length, z.1.getLsbD (b + i) = y.getD i false) ∧
    Only (·.1.getLsbD) (remaining (fun x => .ofFn (input x)) R fun _ => output) ⊤ final

variable [Enc Y] (T : Template G') (which : Fin T.registerCount → ℕ) (input : X → Fin b → Bool) (R : X → Trial Y)
  (output : Y → List Bool)

/-- The template carries out `R x`, the measurements being deferred. A register is touched by one step at most, a call;
so the qubits in use at any time (paper 1, Definition 32.1) are qubits of the template and of one register. -/
structure CarriesOut : Prop where
  wf : T.WellFormed a o
  plain : T.Plain
  reads : T.Reads b
  once : T.registers.Nodup
  runs : Yields 𝒰 (hardwareOf G' T.qubits 𝒰 which) T.steps input R output

/-- The list `l` consists of the steps of the template and of measurements, and carries out `R x` with its measurements.
A qubit that has been measured is only used as a control (paper 1, Definition A.8); the statements ask that the circuits
of `𝒰` are well formed. -/
structure Measures (l : List (Step T.qubits T.registerCount G' ⊕ Fin T.qubits)) : Prop where
  steps : l.filterMap Sum.getLeft? = T.steps
  kept : l.Pairwise fun s s' => ∀ q g, s = .inr q → s' = .inl g → q ∉ g.targets
  runs : Yields 𝒰 ((hardwareOf G' T.qubits 𝒰 which).measuring (·.1)) l input R output

end Template

end QL.Common
