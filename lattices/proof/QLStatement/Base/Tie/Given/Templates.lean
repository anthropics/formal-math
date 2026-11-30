/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Quantum
public import QLStatement.Base.Tie.Circuit.Banks
public import QLStatement.Base.Tie.Circuit.Socket

/-! TRUSTED. A template with copies of a given circuit carries out a printed circuit; a program that makes coherent
calls executes a text. -/

public section

namespace QL

open Crypto Matrix Staged

namespace Common

variable {G G' : Type} [Gates G] [Gates G'] [Gates.Matrices G] [Gates.Matrices G'] (C : QuantumCircuit G) {Y α β : Type}

/-- The circuit without qubits: a program that runs templates with it runs circuits of its own. -/
@[expose, reducible] def QuantumCircuit.empty (G : Type := Gate) [Gates G] : QuantumCircuit G := ⟨0, 0, 0, []⟩

/-- The given circuit: a copy of `𝒟°` is one step, with the name `0`. -/
@[expose] noncomputable def QuantumCircuit.socket : Socket C.inputQubits C.outputQubits :=
  ⟨BitVec C.otherQubits, 0, fun x => named 0 (step (.of fun p q =>
  circuitOperator C.gates (C.join (.ofFn x) (.ofFn p.1) p.2) (C.join (.ofFn x) (.ofFn q.1) q.2)))⟩

/-- For the calls in turn, whether the inverse is applied. -/
@[expose] def _root_.QL.Common.Template.directions {G : Type} [Gates G] (T : Template G) : List Bool :=
  T.steps.filterMap fun | .call inv .. => some inv | _ => none

namespace Template

variable (G') in
/-- Lists of steps on `w` qubits and `r` registers, with copies of `C`. Names are not seen: the copies are
counted by `Template.calls`. -/
@[expose] noncomputable def hardware (w r : ℕ) :
    Hardware (List (Step w r G')) (BitVec w × (Fin r → BitVec C.otherQubits)) :=
  .inOrder (fun s ψ => s.matrix C *ᵥ ψ) (·.1)

/-- With copies of `C`, qubits and registers starting in `|0⟩`, the template carries out `R`, and `out` reads the output
off the qubits. -/
@[expose] def Runs (T : Template G') (out : List Bool → Y) (R : Trial Y) : Prop :=
  ∃ lay, Compiles (hardware G' C T.qubits T.registerCount) T.steps (fun _ : Unit => R.circuit)
    (fun _ => some (0, fun _ => 0)) lay ∧ ∀ t, ∀ y ∈ lay ⟨(), t⟩, out (.ofFn fun i : Fin T.qubits => y.1[i]) = R.out t

/-- With copies of `C` the template is the circuit `𝓢`. The first qubits hold the input and the next ones the output;
the state `𝓢.zero` of the register is `|0⟩`. -/
@[expose] def Carries (T : Template G') {a o : ℕ} (𝓢 : Socket a o) : Prop :=
  ∃ place : (Fin a → Bool) → (Fin o → Bool) × 𝓢.W → BitVec T.qubits × (Fin T.registerCount → BitVec C.otherQubits),
    (∀ x p, ∀ i < a + o, (place x p).1.getLsbD i = (List.ofFn x ++ .ofFn p.1).getD i false) ∧
    (∀ x, let y := place x (fun _ => false, 𝓢.zero); y.2 = 0 ∧ ∀ i ≥ a, y.1.getLsbD i = false) ∧
    Compiles (hardware G' C T.qubits T.registerCount) T.steps 𝓢.circuit (fun p => some (place p.1 p.2)) fun p =>
      some (place p.1 p.2)

end Template

variable {S : Interface} (R : ∀ q, Trial (S.Answer q)) [Enc G']

omit [Gates.Matrices G'] in
/-- The call `q` is a query for a template with `serves q`; `out q` reads the answer off the outcome. -/
@[expose] noncomputable def queryDisplay (serves : S.Query → Template G' → Prop) (out : ∀ q, List Bool → S.Answer q)
    (W : ℕ) :
    Display S (Sight (oracleAndCoin W)) :=
  let D := askDisplay (O := fun _ => List Bool) (fun T : Template G' => T.qubits * 2 + 1) W
  D.withCalls fun q l o => ∃ T, serves q T ∧ ((query T).bind fun bits => .pure (out q (bits.getD []))).Shown D l o

variable (G') in
/-- The template carries out `R q`. -/
@[expose] noncomputable def templateDisplay (out : ∀ q, List Bool → S.Answer q) (W : ℕ) :
    Display S (Sight (oracleAndCoin W)) :=
  queryDisplay (fun q (T : Template G') => T.WellFormed C.inputQubits C.outputQubits ∧ T.Runs C (out q) (R q)) out W

variable [Enc α] [Enc β]

/-- In the format of `Coherent`: told `u` and given `x`, the classical program `P` executes `t`; for the call `q` it
generates a template with copies of `C` that carries out `R q`. -/
@[expose]
def PolyOracleProgram.ExecutesAt (P : PolyOracleProgram) (u : ℕ) (x : α) (t : Alg S (Option β)) (G' : Type := Gate)
    [Gates G'] [Gates.Matrices G'] [Enc G'] : Prop :=
  ∃ out, P.Behaves u x (fun _ => ⊤) fun W => t.Shown (templateDisplay G' C R out W)

/-- Told `u` and given `x`, the quantum program `P` executes `t`; the call `q` is a run of `R q`. -/
@[expose] def PolyQuantumProgram.Executes (P : PolyQuantumProgram) (u : ℕ) (x : α) (t : Alg S (Option β)) : Prop :=
  ∃ (m : S.Query → ℕ) (read : ∀ q, BitVec (m q) → S.Answer q), P.Behaves u x (t.Shown (.trials R read))

end Common

end QL
