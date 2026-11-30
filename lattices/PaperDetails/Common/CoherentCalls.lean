/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits
public import PaperDetails.Common.CircuitAdvice
public import CryptoDefs.Notions

/-! # A circuit whose advice is a mixed state as a solver, and coherent calls to it (paper 2, Definition 19.1) -/

@[expose] public section

namespace QL.Common

open Crypto Matrix

variable {G G' : Type} [Gates G] [Gates G']

/-- The given circuit is applied at most once to each register, and so is its inverse. This speaks of the copies of the
advice only together with `Plain`. -/
def Template.Once (T : Template G') : Prop :=
  (T.steps.filterMap fun | .call inv _ _ k => some (inv, k) | _ => none).Nodup

/-- As `prob`, each register starting in a copy of `σ`. -/
noncomputable def Template.probWithState (T : Template G') [Gates.Matrices G] [Gates.Matrices G']
    (C : QuantumCircuit G) (σ : C.State) (y : BitVec T.qubits) : ℝ :=
  ∑ h, (T.steps.foldl (fun ρ s => Step.matrix C s * ρ * (Step.matrix C s)ᴴ)
    (Matrix.of fun p q : BitVec T.qubits × (Fin T.registerCount → BitVec C.otherQubits) =>
      if p.1 = 0 ∧ q.1 = 0 then ∏ k, σ.1 (p.2 k) (q.2 k) else 0) (y, h) (y, h)).re

variable [Gates.Matrices G]

/-- The circuit as an oracle: the answer is the object that the output bits spell after a leading one. -/
noncomputable def QuantumCircuit.solverWithState (C : QuantumCircuit G) {I : Type} {O : I → Type} [Enc I]
    [∀ x, Enc (O x)] (σ : C.State) : RandomFunction I O :=
  asOracle (C.lawWithState σ) fun _ => reading

/-- The oracle that runs well-formed templates over `G'`, with copies of `C` and of the state `σ`. -/
def QuantumCircuit.specWithState (C : QuantumCircuit G) (σ : C.State) (G' : Type := Gate) [Gates G']
    [Gates.Matrices G'] :
    OracleClass (Template G') fun _ => List Bool :=
  Template.outcomes C.inputQubits C.outputQubits (·.probWithState C σ)

/-- As `Coherent`, with copies of the state `σ`; all templates are `ok`. -/
abbrev PolyOracleProgram.CoherentWithState {α γ : Type} [Enc α] [Enc γ] [Gates.Matrices G'] [Enc G']
    (P : PolyOracleProgram) (u : ℕ) (x : α) (C : QuantumCircuit G) (σ : C.State) (ok : Template G' → Prop) (Q T : ℕ)
    (Φ : PMF (Option γ) → Prop) :
    Prop :=
  P.RunsTemplates u x (C.specWithState σ G') (fun S => S.WellFormed C.inputQubits C.outputQubits ∧ ok S) Q T Φ

end QL.Common
