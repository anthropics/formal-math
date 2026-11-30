/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Quick
public import QLStatement.Base.Tie.Circuit.Applied
public import QLStatement.Base.Routines.Chain

/-! TRUSTED. Paper 3: the circuits for the controlled rotations and phase shifts. -/

public section

namespace QL.P02

open Common

/-- P03 Section 2.4: each controlled rotation and each controlled phase shift «is approximated, up to a global phase, by
polynomially many gates of the fixed gate set». The operators that stand for them are those of circuits over `G`, which
are written in time polynomial in the precision `e` and in `d`. They act on the output register; the other qubits are
`|0⟩` before and after. -/
@[expose] def Turns.Quick (G : Type) [Gates G] [Gates.Matrices G] [Enc G] [Turns] : Prop :=
  ∃ C : Bool × ℕ × ℕ → QuantumCircuit G, FPIn (fun p : Bool × ℕ × ℕ => p.2.1 + p.2.2) id C ∧ ∀ k e d,
    let D := C (k, e, d)
    let state (x : Two × Further) := D.join [] (decide (x.1.1 = 1) :: decide (x.1.2 = 1) :: .ofFn (x.2 · = 1)) 0
    D.Unitary ∧ D.outputQubits = Turns.spare + 2 ∧
      ∀ x y, circuitOperator D.gates (state x) (state y) = (bif k then Turns.shift else Turns.rot) e d x y

end QL.P02
