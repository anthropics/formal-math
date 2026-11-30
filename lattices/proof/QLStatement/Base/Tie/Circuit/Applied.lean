/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import QLStatement.Base.Registers.Distance
public import QLStatement.Base.Tie.Circuit.Written

/-! TRUSTED. A unitary circuit that applies a printed circuit to a register and leaves its other qubits in `|0⟩`; the
distance of the state of a register from a vector (paper 1, Definition A.8 and Convention A.9). -/

public section

namespace QL

namespace Common

variable {X : Type} {A B : X → Type} [∀ x, Enc (A x)] [∀ x, Enc (B x)]

/-- With `input x` in the input register, ONE unitary circuit carries out `U x`. At the beginning and at the end the
output register holds the string `src x a` or `tgt x b` that stands for the basis state, and all other qubits are in the
state `|0⟩`. -/
@[expose] def QuantumCircuit.AppliesOn {G : Type} [Gates G] [Gates.Matrices G] (C : QuantumCircuit G)
    (input : X → List Bool) (U : ∀ x, Staged (A x) (B x)) (src : ∀ x, A x → List Bool) (tgt : ∀ x, B x → List Bool) :
    Prop :=
  C.WellFormed ∧ C.Unitary ∧ (∀ x, (input x).length ≤ C.inputQubits) ∧ (∀ x a, (src x a).length ≤ C.outputQubits) ∧
    ∃ final,
    Compiles (Placed.hardware _ G) C.gates U (fun a => some (C.join (input a.1) (src a.1 a.2) 0)) final ∧
    ∀ x b, ∀ z ∈ final ⟨x, b⟩, (tgt x b).length ≤ C.outputQubits ∧ z = C.join (input x) (tgt x b) 0

/-- From the parameters `p` the program writes, in `T` steps, a circuit over `𝒢` that applies `U x` when its input
register holds `x`. Nothing is asked of parameters for which there is no input. -/
@[expose] def BuildsOn (𝒢 : GateSet) (P : Crypto.Prog Empty Empty) {α : Type} [Enc α] [Enc X] (p : α) (T : ℝ)
    (U : ∀ x, Staged (A x) (B x)) (src : ∀ x, A x → List Bool) (tgt : ∀ x, B x → List Bool) : Prop :=
  Nonempty X → DeterministicTime P p T fun C : QuantumCircuit 𝒢.Gate => C.size ≤ T ∧ C.AppliesOn bitsOf U src tgt

/-- The strings are the bits of the basis states. For `A x = Unit` the circuit starts on `|0⟩`. -/
@[expose] def Builds (𝒢 : GateSet) (P : Crypto.Prog Empty Empty) {α : Type} [Enc α] [Enc X] (p : α) (T : ℝ)
    (U : ∀ x, Staged (A x) (B x)) : Prop :=
  BuildsOn 𝒢 P p T U (fun _ => bitsOf) fun _ => bitsOf

/-- A register that consists of cells of `b` qubits: each holds a string, followed by zeros. -/
@[expose] def inCells (b : ℕ) (l : List (List Bool)) : List Bool := l.flatMap (List.takeD b · false)

/-- From the parameters `p` the program computes, in `t` steps each, the operations of a circuit over `𝒢` of size at
most `T` that applies `U x` to a register of cells when its input register holds `x`; `src x a` and `tgt x b` are the
strings in the cells. Nothing is asked of parameters for which there is no input. -/
@[expose] def ListsOnCells (𝒢 : GateSet) (P : Crypto.Prog Empty Empty) {α : Type} [Enc α] [Enc X] (p : α) (t T : ℝ)
    (U : ∀ x, Staged (A x) (B x)) (src : ∀ x, A x → List (List Bool)) (tgt : ∀ x, B x → List (List Bool)) : Prop :=
  Nonempty X → ∃ (C : QuantumCircuit 𝒢.Gate) (b : ℕ), C.IsUniform P p t ∧ C.size ≤ T ∧
    (∀ x a, ∀ s ∈ src x a, s.length ≤ b) ∧ (∀ x a, ∀ s ∈ tgt x a, s.length ≤ b) ∧
    C.AppliesOn bitsOf U (fun x a => inCells b (src x a)) fun x a => inCells b (tgt x a)

end Common

variable {T Z : Type}

/-- Convention A.9, Distances and Registers: the vector `ψ` is within `δ` of `φ`, the basis state `t` of the qubits
being identified with `|val t⟩`. The global phase that the convention allows is not in this notion: a statement that
needs it multiplies `φ`. As `Z` may be infinite, all finite parts of the sum of squares are bounded. `Prepares` is the
form for a list of gates and a register of words. -/
@[expose] def StateNear (val : T → Z) (ψ : T → ℂ) (φ : Z → ℂ) (δ : ℝ) : Prop :=
  val.Injective ∧ ∀ F : Finset Z, √(∑ z ∈ F, ‖Function.extend val ψ 0 z - φ z‖ ^ 2) ≤ δ

end QL
