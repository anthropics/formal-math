/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import CryptoDefs.Notions
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.LinearAlgebra.Span.Defs

/-! # Paper 1: what the decomposition circuit (Construction 36.4) is made of -/

@[expose] public section

namespace QL

/-- Step 2 of the proof of Theorem 5.2, for one `q = q_a`: the nonzero ones among the `p q`, the `p - p q` and
`q ∏ (1 - p)`. -/
def Pair.splitBy {R : Type} [Ring R] [DecidableEq R] (l : List R) (q : R) : List R :=
  (l.flatMap (fun p => [p * q, p - p * q]) ++ [q * (l.map (1 - ·)).prod]).filter (· ≠ 0)

/-- The group with the basis `B`. -/
abbrev Pair.spannedBy {M : Type} [AddCommGroup M] (B : List M) : Submodule ℤ M := .span ℤ {y | y ∈ B}

/-- The sublattices with these bases. -/
def Pair.spans {ι : Type} (l : List (List (ι → ℚ))) : List (Submodule ℤ (ι → ℚ)) := l.map spannedBy

/-- The circuits with the input register of `C` that begin with the operations of `C`, on qubits of their own. -/
def Common.QuantumCircuit.extensions {G : Type} [Gates G] (C : Common.QuantumCircuit G) :
    Set (Common.QuantumCircuit G) :=
  {D | D.inputQubits = C.inputQubits ∧
    ∃ place : Fin (C.inputQubits + C.outputQubits + C.otherQubits) ↪
      Fin (D.inputQubits + D.outputQubits + D.otherQubits), (∀ q, q.1 < C.inputQubits → place q = q.1) ∧
    C.steps.map (Sum.map (fun g => ⟨g.gate, place ∘ g.qubit, place.injective.comp g.distinct⟩) place) <+: D.steps}

end QL
