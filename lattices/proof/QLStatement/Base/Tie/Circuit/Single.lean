/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import QLStatement.Base.Tie.Circuit.Swaps

/-! TRUSTED. Paper 1, Lemma 13.1: a quantum algorithm is simulated by a single circuit. Nothing is assumed. -/

public section

namespace QL

open Crypto Common

/-- The circuits `D` have an input register of `β` qubits and an output register of `m` qubits. On every input with
`halts ps T input` the output is `y` with probability `p ps T input m y`. -/
@[expose]
def Simulate {G : Type} [Gates G] [Gates.Matrices G] (D : CircuitSizes → QuantumCircuit G)
    (halts : List ℕ → ℕ → List Word → Prop) (p : List ℕ → ℕ → List Word → ∀ m, BitVec m → ℝ) : Prop :=
  ∀ (ps : List ℕ) (β T m : ℕ),
    let C := D (ps.map .mk, ⟨β⟩, ⟨T⟩, ⟨m⟩)
    C.WellFormed ∧ C.inputQubits = β ∧ C.outputQubits = m ∧ ∀ x : BitVec β, halts ps T (toWords x) → ∀ y : BitVec m,
      C.prob (x.getLsbD ·) (y.getLsbD ·) = p ps T (toWords x) m y

/-- The circuits `D` simulate the program `A` of the machine. -/
abbrev Simulates (A : Prog Empty Empty) (D : CircuitSizes → QuantumCircuit) : Prop :=
  Simulate D (fun ps T input => EndsWithin A ps input T) fun ps T input _ y => outputWeight A ps T input (· = y)

/-- The circuits have polynomially many elementary operations (proof of Lemma 13.1, Step 2). -/
@[expose] def FewSteps {G : Type} [Gates G] (D : CircuitSizes → QuantumCircuit G) : Prop :=
  ∃ d, ∀ p, (D p).steps.length ≤ (leafCount p + 2) ^ d

/-- The circuits are those of the proof of Lemma 13.1 for the program `A`, with `3 T` cells and `T` rounds (the numbers
`C T` of the proof: a step is at most one operation, on at most three qubits): the operations that they describe and the
states that they hold are those of the branches of `A`, stopped after `T` steps. The output is zero if `A` has been
stopped. -/
@[expose] def AsPrinted (A : Prog Empty Empty) (D : CircuitSizes → QuantumCircuit) : Prop :=
  FewSteps D ∧ ∀ (ps : List ℕ) β T m, Deferred.Swapping (D (ps.map .mk, ⟨β⟩, ⟨T⟩, ⟨m⟩)) (3 * T) T fun x l past y =>
    ∃ o, Deferred.Timed A ps (toWords x) T l past o ∧ y = o.getD 0

/-- Lemma 13.1 for a program `A` of the machine, over the gates of the machine: `W` constructs the circuits in
polynomial time from `β` and `T`, the numbers that `A` is told (none, for an algorithm as printed) and the number `m` of
bits on which the machine reads the output. This is the form that Theorem B (d) uses. -/
@[expose] def OneCircuit (A W : Prog Empty Empty) (C : ℕ) : Prop := ∃ D, FPBy W C id D ∧ AsPrinted A D ∧ Simulates A D

/-- Every execution that occurs of the classical program `A`, which tosses coins and executes circuits over `G`, ends
within `T` steps. The first number that `A` is told is the number of bits of its queries. -/
@[expose]
def EndsOver (G : Type) [Gates G] [Gates.Matrices G] [Enc G] (A : Prog (Adjoin (Adjoin Empty)) Empty)
    (ps : List ℕ) (T : ℕ) (input : List Word) : Prop :=
  (executor G (ps.headD 0)).law.prob (m := 0) A ps T input (fun _ => True) = 1

/-- The circuits are those of the proof of Lemma 13.1 for such a program, with `O(T)` cells and rounds: the operations
that they describe and the states that they hold are those of the branches of `A`, stopped after `T` steps, whatever the
outcomes are. The output is zero if `A` has been stopped. -/
@[expose] def AsPrintedOver {G : Type} [Gates G] [Gates.Matrices G] [Enc G] (A : Prog (Adjoin (Adjoin Empty)) Empty)
    (D : CircuitSizes → QuantumCircuit G) : Prop :=
  FewSteps D ∧ ∃ c, ∃ c' ≥ 1, ∀ (ps : List ℕ) β T m,
    Deferred.Swapping (D (ps.map .mk, ⟨β⟩, ⟨T⟩, ⟨m⟩)) (c * T) (c' * T) fun x l past y =>
      A.classical ∧ ∃ (O : Oracle (oracleAndCoin (ps.headD 0))) (o : _),
        Deferred.TimedWith O (Deferred.Unfolds G) A ps (toWords x) T l past o ∧ y = o.getD 0

/-- Lemma 13.1 for a quantum algorithm `A` in the sense of Definition A.8, over the gates `𝒢`: a classical program with
a coin that executes circuits. Steps 2 and 3 of the proof are those of `OneCircuit`; Step 1 unfolds the calls. It is
proved for all `𝒢` with `𝒢.Elementary`. -/
@[expose]
def OneCircuitOver (𝒢 : GateSet) (A : Prog (Adjoin (Adjoin Empty)) Empty) (W : Prog Empty Empty) (C : ℕ) : Prop :=
  ∃ D : CircuitSizes → QuantumCircuit 𝒢.Gate, FPBy W C id D ∧ AsPrintedOver A D ∧
    Simulate D (EndsOver 𝒢.Gate A) fun ps T input _ y =>
      ((executor 𝒢.Gate (ps.headD 0)).law.prob A ps T input (·.out = y)).toReal

end QL
