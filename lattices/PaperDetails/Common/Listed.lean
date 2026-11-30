/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import CryptoDefs.Notions
public import Mathlib.Analysis.Matrix.PosDef

/-! Circuits whose operations a program lists one after the other; the space of a circuit (paper 1, Definitions A.8 and
32.1). -/

@[expose] public section

namespace QL.Common

/-- The deterministic program `P` computes the members of a list one after the other, in `T` steps and memory `T` each:
from the note `s` it computes the next member and the next note, of at most `T` bits, and `nil` after the last
member. -/
inductive InTurn (P : Crypto.Prog Empty Empty) (T : ℝ) : BinaryTree → List BinaryTree → Prop
  | stop {s} : DeterministicTime P s T (· = BinaryTree.nil) → InTurn P T s []
  | next {s v s' l} : DeterministicTime P s T (· = BinaryTree.cons v s') → bitSize s' ≤ T → InTurn P T s' l →
    InTurn P T s (v :: l)

namespace QuantumCircuit

variable {G : Type} [Gates G] (C : QuantumCircuit G)

/-- Definition A.8, uniform families: given the parameters `p`, the program computes the lengths of the registers and
then the operations of the circuit, in `T` steps each. The first note is `p`, paired with an empty state. -/
def IsUniform {α : Type} [Enc G] [Enc α] (P : Crypto.Prog Empty Empty) (p : α) (T : ℝ) : Prop :=
  InTurn P T (enc ((), p)) (enc (C.inputQubits, C.outputQubits, C.otherQubits) :: C.steps.map enc)

/-- A gate or a measurement in `l` acts on the qubit `q`. -/
def Touches {n : ℕ} (l : List (Placed n G ⊕ Fin n)) (q : Fin n) : Prop :=
  ∃ s ∈ l, s.elim (fun g => q ∈ Set.range g.qubit) (· = q)

/-- The qubits in use at the time `t`: those of the input register; those on which an operation acts not later than `t`,
and on which an operation acts not earlier than `t` or which belong to the output register; at the end, the output
register. -/
def inUse (t : ℕ) : Set (Fin (C.inputQubits + C.outputQubits + C.otherQubits)) :=
  {q | q < C.inputQubits ∨ Touches (C.steps.take (t + 1)) q ∧
    (Touches (C.steps.drop t) q ∨ q < C.inputQubits + C.outputQubits) ∨
    C.steps.length ≤ t ∧ q < C.inputQubits + C.outputQubits}

/-- Definition 32.1: the space of the circuit is at most `s`. -/
def SpaceAtMost (s : ℝ) : Prop := ∀ t, (C.inUse t).ncard ≤ s

end QuantumCircuit

end QL.Common
