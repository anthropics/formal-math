/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDetails.Common.CoherentCalls
public import PaperDetails.Common.Oracle

/-! # Paper 2: quantum algorithms that also have a form on the quantum machine and a form with coherent calls -/

@[expose] public section

namespace QL.P02

open Common Crypto

variable {𝒢 : GateSet} {α γ : Type} [Enc α] [Enc γ]

/-- The law of the output of a run, without advice (on state vectors) or with the advice `σ`. -/
noncomputable def outputLaw (D : QuantumCircuit 𝒢.Gate) :
    Option D.State → (Fin D.inputQubits → Bool) → PMF (Fin D.outputQubits → Bool)
  | none => D.law
  | some σ => D.lawWithState σ

/-- The circuit as a solver: the answer is the object that its output bits spell after a leading one. -/
noncomputable def asSolver {I O : Type} [Enc I] [Enc O] (D : QuantumCircuit 𝒢.Gate) (σ : Option D.State) :
    RandomFunction I fun _ => O :=
  QuantumCircuit.asOracle (outputLaw D σ) fun _ => reading

/-- The circuit as a solver of a promise problem: the answer is its first output bit. -/
noncomputable def asDecider {I : Type} [Enc I] (D : QuantumCircuit 𝒢.Gate) (σ : Option D.State) :
    RandomFunction I fun _ => Bool :=
  QuantumCircuit.asOracle (outputLaw D σ) fun _ => List.head?

/-- A quantum algorithm in three forms (Section 19.1): a program of the quantum machine, for circuits without advice; a
classical program that has circuits over the gate set run on fresh qubits and on copies of the advice; and a classical
program that is not given the circuit, but makes coherent calls to it (Definition 19.1). -/
structure QuantumAlgorithm : Type 1 where
  machine : Prog Empty Empty
  degree : ℕ
  control : PolyOracleProgram
  caller : PolyOracleProgram
  sizeDegree : ℕ

/-- Given `x`, the circuit `D` and copies of its advice `σ`, if any, the output is `good` with probability at least `p`,
in time polynomial in `u` and the lengths of `x` and `D`; this bounds the number of copies. The same holds for coherent
calls, each counted as one step (`σ` may be `|0⟩`): of `D` only the lengths of input and output are given; `D` without
its measurements and its inverse act at most once each on a copy of `σ`, and nothing else acts on it (the sentence
after Theorem C; a measured qubit is only a control afterward, so a run of `D` is such a call). -/
def QuantumAlgorithm.Finds (Q : QuantumAlgorithm) (u : ℕ) (x : α) (D : QuantumCircuit 𝒢.Gate) (good : γ → Prop)
    (p : ℝ) :
    Option D.State → Prop
  | none => QuantumTime Q.machine (x, D) ((bitSize (x, D) + u + 2) ^ Q.degree) good p
  | some σ =>
    let likely (μ : PMF (Option γ)) := p ≤ μ.prob {o | ∃ y ∈ o, good y}
    let x' := (x, unary D.inputQubits, unary D.outputQubits)
    let size := (bitSize x' + u + 2) ^ Q.sizeDegree
    Q.control.Untold ∧ Q.control.Runs u (x, D) (Density.laboratory σ.1 𝒢.Gate).spec ⊤ ⊤ likely ∧ Q.caller.Untold ∧
      Q.caller.CoherentWithState u x' D σ (fun T : Template 𝒢.Gate => T.Plain ∧ T.Once) size size likely

end QL.P02
