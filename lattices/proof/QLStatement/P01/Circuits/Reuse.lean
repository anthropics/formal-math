/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Quantum

/-! TRUSTED; no machine here. Paper 1, after Definition 32.1: circuits in which qubits are reset and used again. -/

public section

namespace QL.Common.QuantumCircuit

open Crypto Matrix

variable {G κ : Type} [Gates G] {n : ℕ}

/-- An elementary operation, or the reset of a qubit. -/
abbrev Move (n : ℕ) (G : Type) [Gates G] : Type := (Placed n G ⊕ Fin n) ⊕ Fin n

/-- The operation, with its qubits at their places. -/
@[expose] def stepAt (place : Fin n → ℕ) : Placed n G ⊕ Fin n → G × List ℕ ⊕ ℕ :=
  Sum.map (fun g => (g.gate, .ofFn (place ∘ g.qubit))) place

/-- `z` with `b` in the qubit `q`. -/
@[expose] def put (q : Fin n) (b : Bool) (z : BitVec n) : BitVec n := .ofFnLE (Function.update (z[·]) q b)

/-- The event `T` speaks of the outcomes `o` of the measurements and of the qubits at the places `out`. -/
@[expose] def event (out : κ → ℕ) (T : List Bool → Set (κ → Bool)) (o : List Bool) : Set (BitVec n) :=
  {z | (fun k => z.getLsbD (out k)) ∈ T o}

open Classical in
/-- The probability of the event `T`, which depends on the outcomes of the measurements and on a measurement of all
qubits at the end. In a reset the qubit is measured and set to `|0⟩`, and the outcome is not kept. -/
@[expose] noncomputable def chance [Gates.Matrices G] :
    List (Move n G) → (BitVec n → ℂ) → (List Bool → Set (BitVec n)) → ℝ
  | [], ψ, T => ∑ z with z ∈ T [], ‖ψ z‖ ^ 2
  | .inl (.inl g) :: l, ψ, T => chance l (g.operator *ᵥ ψ) T
  | .inl (.inr q) :: l, ψ, T => ∑ b, chance l (fun z => if z[q] = b then ψ z else 0) fun o => T (b :: o)
  | .inr q :: l, ψ, T => ∑ b, chance l (fun z => if z[q] then 0 else ψ (put q b z)) T

end QL.Common.QuantumCircuit
