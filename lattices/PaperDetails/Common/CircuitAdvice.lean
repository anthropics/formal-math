/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Circuits

/-! Runs of circuits and templates with a pure state as advice. -/

@[expose] public section

namespace QL.Common

open Crypto Matrix

variable {G G' : Type} [Gates G] [Gates G']

namespace QuantumCircuit

variable (C : QuantumCircuit G)

/-- Advice: a unit vector on the qubits outside the two registers (a mixed state is purified on qubits on which no gate
acts). -/
def Advice : Type := {φ : BitVec C.otherQubits → ℂ // ∑ h, ‖φ h‖ ^ 2 = 1}

/-- No advice: the state `|0⟩`. -/
def blank : C.Advice := ⟨Pi.single 0 1, by simp [Pi.single_apply, apply_ite]⟩

variable [Gates.Matrices G]

/-- As `prob`, the qubits outside the two registers starting in `φ`. -/
noncomputable def probFrom (φ : C.Advice) (x : Fin C.inputQubits → Bool) (y : Fin C.outputQubits → Bool) : ℝ :=
  ((branches C.steps (∑ h, Pi.single (C.join (.ofFn x) [] h) (φ.1 h))).map fun ψ =>
    ∑ h, ∑ x' : Fin C.inputQubits → Bool, ‖ψ (C.join (.ofFn x') (.ofFn y) h)‖ ^ 2).sum

/-- The law of the output. -/
noncomputable def lawFrom (φ : C.Advice) (x : Fin C.inputQubits → Bool) : PMF (Fin C.outputQubits → Bool) :=
  lawWith (C.probFrom φ x)

end QuantumCircuit

/-- The oracle that answers a template `T` whose calls fit `a` input and `o` output qubits by outcomes `y` of
probability `p T y`. -/
def Template.outcomes (a o : ℕ) (p : ∀ T : Template G', BitVec T.qubits → ℝ) :
    OracleClass (Template G') fun _ => List Bool := fun T =>
  {μ | T.WellFormed a o → ∀ y : BitVec T.qubits, μ (some (List.ofFn fun i : Fin T.qubits => y[i])) = .ofReal (p T y)}

variable [Gates.Matrices G]

namespace Template

variable [Gates.Matrices G'] (T : Template G') (C : QuantumCircuit G) (φ : C.Advice)

/-- The state after the steps, when the qubits start in `|z⟩` and each register in a copy of `φ`. -/
noncomputable def finalFrom (z : BitVec T.qubits) :
    BitVec T.qubits × (Fin T.registerCount → BitVec C.otherQubits) → ℂ :=
  T.steps.foldl (fun ψ s => s.matrix C *ᵥ ψ) fun p => if p.1 = z then ∏ k, φ.1 (p.2 k) else 0

/-- As `prob`, each register starting in a copy of `φ`. -/
noncomputable def probFrom (y : BitVec T.qubits) : ℝ := ∑ h, ‖T.finalFrom C φ 0 (y, h)‖ ^ 2

end Template

/-- As `spec`, with copies of `φ`. -/
def QuantumCircuit.specFrom (C : QuantumCircuit G) (φ : C.Advice) (G' : Type := Gate) [Gates G'] [Gates.Matrices G'] :
    OracleClass (Template G') fun _ => List Bool :=
  Template.outcomes C.inputQubits C.outputQubits (·.probFrom C φ)

end QL.Common
