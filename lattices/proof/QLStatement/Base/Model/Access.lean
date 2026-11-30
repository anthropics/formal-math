/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDetails.Common.CircuitOracles
public import QLStatement.Base.Model.Crypto
public import QLStatement.Base.Number.NumberField
public import PaperDetails.Common.NearGaussian
public import PaperDetails.Common.Devices

/-! TRUSTED. Access to an oracle, to a quantum circuit and to copies of its advice, for paper 2 and the statements on
[Reg09], [PRS17], [MP12]. -/

public section

namespace QL

open Crypto Cryptography

namespace Common

/-- The type of the ways to run a program of the type `M`. Each way that is defined below, and
`PolyOracleProgram.Returns`, `PolyQuantumProgram.Returns`, says: told `u` and given `x`, the program runs in time
polynomial in `u` and the length of its input, and the law of its output satisfies `Φ`. -/
abbrev Access (M : Type 1) : Type 1 :=
  ∀ {α γ : Type} [Enc α] [Enc γ], M → ℕ → α → (PMF (Option γ) → Prop) → Prop

/-- ORACLE ACCESS: a classical probabilistic algorithm with calls to a stateless oracle. -/
@[expose] def oracleAccess {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (𝒪 : RandomFunction I O) :
    Access PolyOracleProgram :=
  fun P u x Φ => P.Runs u x 𝒪.spec ⊤ ⊤ Φ

section

variable {G : Type} [Gates G] [Gates.Matrices G] [Enc G]

/-- A program that runs templates, with the exponent of their size. -/
structure Templater : Type 1 where
  alg : PolyOracleProgram
  exponent : ℕ

/-- The algorithm runs templates over `G` that are `ok`, with copies of `C`, of its inverse and of the advice `σ`, of
polynomial size in all. Of `C` it knows the numbers of input and output bits. -/
@[expose] def templateAccess (ok : Template G → Prop) (C : QuantumCircuit G) (σ : C.State) : Access Templater :=
  fun P u x Φ =>
    let y := (x, unary C.inputQubits, unary C.outputQubits)
    let N := ((bitsOf y).length + u + 2) ^ P.exponent
    P.alg.CoherentWithState u y C σ ok N N Φ

/-- ACCESS TO THE CIRCUIT AND TO COPIES OF ITS ADVICE, pure or mixed, which only the copies of `C` and of its inverse
touch. -/
abbrev circuitAccess (C : QuantumCircuit G) (σ : C.State) : Access Templater := templateAccess Template.Plain C σ

/-- The three forms in which a quantum algorithm is given a quantum circuit over `G` in the cited reductions. Paper 2
has forms of its own, for one fixed circuit: it and its inverse are each applied at most once to each copy
(`P02.End.Form`). -/
inductive QBox (G : Type) [Gates G] : Type
  /-- coherent calls to the circuit, and copies of its advice, pure or mixed -/
  | calls (C : QuantumCircuit G) (wf : C.WellFormed) (σ : C.State)
  /-- a circuit without advice, in the input of a program of the quantum machine -/
  | given (C : QuantumCircuit G) (wf : C.WellFormed)
  /-- a circuit in the input of a classical program, which runs circuits on copies of the advice, pure or mixed -/
  | device (D : Density.Device G) (σ : QState D.adviceQubits) (h : Density.IsState σ)

/-- A quantum algorithm that is given a circuit: one program for each form. -/
structure QProg : Type 1 where
  calls : Templater
  given : PolyQuantumProgram
  device : PolyOracleProgram

/-- The circuit as a test: the answer is the first output bit. -/
@[expose] noncomputable def QBox.test {I : Type} [Enc I] : QBox G → RandomFunction I fun _ => Bool
  | calls C _ σ => C.deciderWithState σ
  | given C _ => C.decider
  | device D σ _ => D.ask σ List.head?

/-- The circuit as a solver: the answer is the object that the output bits spell. -/
@[expose] noncomputable def QBox.orc {I O : Type} [Enc I] [Enc O] : QBox G → RandomFunction I fun _ => O
  | calls C _ σ => C.solverWithState σ
  | given C _ => C.solver
  | device D σ _ => D.ask σ reading

/-- ACCESS to a circuit, in the form in which it is given. -/
@[expose] def QBox.access : QBox G → Access QProg
  | calls C _ σ => fun P => circuitAccess C σ P.calls
  | given C _ => fun P u x => P.given.Returns u (x, C)
  | device D σ _ => fun P u x => oracleAccess (Density.laboratory σ G) P.device u (x, D)

end

variable {M : Type 1} (R : Access M) {β : Type} [Enc β] (P : M) (u : ℕ) (a : β)

/-- Given the parameters `a` and any instance of `A`, the program returns a solution with probability at least `p`. -/
@[expose] def Access.Solves {I : Type} {O : I → Type} [Enc I] [∀ x, Enc (O x)] (A : Search I O) (p : ℝ) : Prop :=
  ∀ x, A.IsInstance x → R P u (a, x) fun μ => p ≤ A.wins x μ

/-- `DGS` up to the distance `δ`. Given a basis of `L` and `w = r²`, where `ok L r` (in all uses a positive lower bound
for `r` if `n ≥ 1`), the program returns a sample from `D_(L,r)`. The other problems are in
`PaperDefs/Common/Lattices` and `PaperDetails/Common/LatticeProblems`. -/
@[expose] def Access.Samples (n : ℕ) (ok : Submodule ℤ (EuclideanSpace ℝ (Fin n)) → ℝ → Prop) (δ : ℝ) : Prop :=
  ∀ (B : RatMatrix n n) (w : ℚ), HasIndependentColumns B → ok (latticeOf B) √w → R P u (a, B, w) (NearGaussian B 0 √w δ)

end Common

end QL
