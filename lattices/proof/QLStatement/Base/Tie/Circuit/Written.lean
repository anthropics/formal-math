/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Listed
public import QLStatement.Base.Machine.Run
public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Tie.Circuit.Stages

/-! TRUSTED. A written list of operations carries out a printed circuit: it falls into consecutive segments, one for
each stage. -/

public section

namespace QL

open Matrix Trial

/-- Lists of gates from `G` on `w` qubits. -/
@[expose] noncomputable def Placed.hardware (w : ℕ) (G : Type) [Gates G] [Gates.Matrices G] :
    Hardware (List (Placed w G)) (BitVec w) := .inOrder (fun g ψ => g.operator *ᵥ ψ) id (some Common.target)

/-- Lists of operations of `H` and of measurements. A printed step is carried out by operations alone, and a printed
measurement by the measurements of qubits that spell the value. -/
@[expose] def Hardware.measuring {P Λ : Type} {w : ℕ} (H : Hardware (List P) Λ) (bits : Λ → BitVec w) :
    Hardware (List (P ⊕ Fin w)) Λ where
  append := (· ++ ·)
  name _ l := l
  settles := H.settles
  applies l _ _ _ U lay lay' := ∃ operations, l = operations.map .inl ∧ H.applies operations U lay lay'
  shows l _ v lay := l = [] ∧ H.shows [] v lay
  leaves l _ v alike lay := l = [] ∧ H.leaves [] v alike lay
  measures l _ _ v lay lay' := H.measures [] v lay lay' ∧ ∃ qubits : List (Fin w), l = qubits.map .inr ∧
    ∀ a, ∀ z ∈ lay a, ∀ i, (qubits.map ((bits z)[·])).getD i false = (v a.1 a.2).prefixCode.getD i false
  guards l := H.guards (l.filterMap Sum.getLeft?)

/-- Lists of gates and measurements on `w` qubits. -/
@[expose] noncomputable def Placed.measuring (w : ℕ) (G : Type) [Gates G] [Gates.Matrices G] :
    Hardware (List (Placed w G ⊕ Fin w)) (BitVec w) := (hardware w G).measuring id

namespace Common

variable {X : Type} {Y : X → Type} [∀ x, Enc (Y x)] (input : X → List Bool) (R : ∀ x, Trial (Y x))

/-- The bits that may remain on qubits: those of the input, of the string for the output, and what `R x` keeps. -/
@[expose] noncomputable def remaining (output : ∀ x, Y x → List Bool) (t : Σ x, (R x).T) : List Bool × ℕ → Bool :=
  both ((input t.1).getD ·.2 false) (both ((output _ ((R _).out t.2)).getD ·.2 false) ((R _).keeping.kept t.2))

/-- With `input x` in the input register, ONE circuit carries out `R x`, with its measurements; at the end the output
register begins with the string `output` for the output, which consists of its bits unless said otherwise. Each qubit
then holds one of the `remaining` bits, the same one for all inputs and outcomes, or a constant: all else has been
uncomputed. -/
@[expose] def QuantumCircuit.CarriesOut {G : Type} [Gates G] [Gates.Matrices G] (C : QuantumCircuit G)
    (output : ∀ x, Y x → List Bool := fun _ => bitsOf) : Prop :=
  C.WellFormed ∧ (∀ x, (input x).length ≤ C.inputQubits) ∧ ∃ final,
    Compiles (Placed.measuring _ G) C.steps (fun x => (R x).circuit) (fun a => some (C.join (input a.1) [] 0)) final ∧
    (∀ x t, ∀ z ∈ final ⟨x, t⟩, ∃ y h, output x ((R x).out t) <+: y ∧ y.length ≤ C.outputQubits ∧
      z = C.join (input x) y h) ∧ Only BitVec.getLsbD (remaining input R output) ⊤ final

end Common

end QL
