/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits

/-! Circuits with quantum advice, and calls to them. -/

@[expose] public section

namespace QL.Density

open Crypto

variable {w : ℕ}

/-- The bits `x` are written into (added to) the qubits `l`; bits beyond the length of `l` are dropped. -/
noncomputable def write (l : List (Fin w)) (x : List Bool) (σ : QState w) : QState w :=
  (l.zip x).foldl (fun σ p => if p.2 then (onQubits Gate.x.mat fun _ => p.1).conj σ else σ) σ

variable {G : Type} [Gates G]

/-- A circuit with quantum advice: some qubits hold the advice, the others are in the state `0`; the input is written
into the qubits `input`, and the qubits `output` are measured at the end. It is not asked that `input` lists distinct
qubits outside the advice, nor that a measured qubit is only a control afterward, which admits more circuits. -/
structure Device (G : Type := Gate) [Gates G] : Type where
  (adviceQubits zeroQubits : ℕ)
  circuit : StepList (adviceQubits + zeroQubits) G
  input : List (Fin (adviceQubits + zeroQubits))
  output : List (Fin (adviceQubits + zeroQubits))

/-- The law of the output on the input `x`. -/
noncomputable def Device.law [Gates.Matrices G] (D : Device G) (σ : QState D.adviceQubits) (x : List Bool) :
    PMF (List Bool) :=
  (results D.output (D.circuit.act (write D.input x (σ.extend D.zeroQubits)))).map List.ofFn

/-- The numbers of qubits are written in unary, as lists of that length. -/
instance [Enc G] : Enc (Device G) :=
  ⟨fun D => enc (unary D.adviceQubits, unary D.zeroQubits, D.circuit, D.input.map (·.1),
    D.output.map (·.1))⟩

/-- A call to the circuit `D` with the advice `σ`; the answer is read from the output bits by `rd`. There is none if the
input does not fit; further input qubits are left as they are. -/
noncomputable abbrev Device.ask {G I O : Type} [Gates G] [Gates.Matrices G] [Enc I] (D : Density.Device G)
    (σ : QState D.adviceQubits) (rd : List Bool → Option O) :
    Common.RandomFunction I fun _ => O := fun x =>
  if (bitsOf x).length ≤ D.input.length then (D.law σ (bitsOf x)).map rd else .pure none

end QL.Density
