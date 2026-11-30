/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Circuit.Written

/-! TRUSTED. Paper 1, proofs of Proposition 7.3 and Theorem 26.1 (b): a circuit that takes an input (Convention A.9),
preceded by NOT gates that write the input into fresh qubits and followed by the same gates. -/

public section

namespace QL

open Crypto

/-- Gates on `a + k` qubits that do not depend on the input. -/
structure InputCircuit (k : ℕ) (G : Type := Gate) [Gates G] [Gates.Matrices G] : Type where
  a : ℕ
  /-- the number of qubits for the input -/
  n : ℕ
  /-- the qubit for the bit `i` -/
  cell : Fin n ↪ Fin (a + k)
  /-- the NOT gate on it -/
  not : Fin n → List (Placed (a + k) G)
  negates : ∀ i, (not i).length = 1 ∧ circuitOperator (not i) = onQubits Gate.x.mat fun _ => cell i
  /-- the circuit that reads the input -/
  core : List (Placed (a + k) G)
  /-- it uses the input only as a control -/
  controls : ∀ g ∈ core, ∀ i, cell i ∉ Common.target g

/-- The number of qubits. -/
abbrev InputCircuit.qubits {k : ℕ} {G : Type} [Gates G] [Gates.Matrices G] (F : InputCircuit k G) : ℕ := F.a + k

/-- The input `x` is written, the circuit is applied, and `x` is erased. -/
@[expose] def InputCircuit.gates {k : ℕ} {G : Type} [Gates G] [Gates.Matrices G] (F : InputCircuit k G)
    (x : List Bool) :
    List (Placed (F.a + k) G) :=
  let write := ((List.finRange F.n).filter fun i : Fin F.n => x.getD i false).flatMap F.not
  write ++ (F.core ++ write)

/-- The qubits for the input hold `x`; all others are zero. -/
@[expose] noncomputable def InputCircuit.start {k : ℕ} {G : Type} [Gates G] [Gates.Matrices G] (F : InputCircuit k G)
    (x : List Bool) : BitVec (F.a + k) := .ofFnLE (Function.extend F.cell (x.getD · false) fun _ => false)

/-- Between the NOT gates that write `input x`, ONE list of gates carries out `C x` for every `x`; at its end the basis
state `t`, if it occurs, is the word `final ⟨x, t⟩`. -/
@[expose] def InputCircuit.CarriesOut {k : ℕ} {G X : Type} [Gates G] [Gates.Matrices G] (F : InputCircuit k G)
    (input : X → List Bool) {T : X → Type} (C : ∀ x, Staged Unit (T x)) (final : Layout (BitVec (F.a + k)) T) : Prop :=
  (∀ x, (input x).length ≤ F.n) ∧
    Compiles (Placed.hardware _ G) F.core C (fun a => some (F.start (input a.1))) final

/-- The number of further qubits, and the NOT gates for all bits of the input. -/
@[expose] def InputCircuit.frame {k : ℕ} {G : Type} [Gates G] [Gates.Matrices G] (F : InputCircuit k G) :
    ℕ × List (Placed (F.a + k) G) := (F.a, (List.finRange F.n).flatMap F.not)

/-- Given the parameters `p`, the program computes the frame and then the gates of the circuit that reads the input, one
after the other, in `T` steps each. -/
@[expose] def InputCircuit.IsUniform {k : ℕ} {G α : Type} [Gates G] [Gates.Matrices G] [Enc G] [Enc α]
    (F : InputCircuit k G) (P : Prog Empty Empty) (p : α) (T : ℝ) : Prop :=
  Common.InTurn P T (enc ((), p)) (enc F.frame :: F.core.map enc)

end QL
