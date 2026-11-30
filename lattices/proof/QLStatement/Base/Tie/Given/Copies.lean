/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Access
public import QLStatement.Base.Tie.Given.Scripts

/-! TRUSTED. A quantum algorithm that is given a circuit and copies of its advice (papers 2 and 3, Sections 19.1 and
2.1) follows a printed algorithm: the circuits that it runs are templates, written out with the gates of the given
circuit. -/

public section

namespace QL

open Crypto

namespace Density

/-! ## The unitary implementation of a circuit with measurements -/

/-- One of the gates is the CNOT gate. -/
class Cnot (G : Type) [Gates G] [Gates.Matrices G] : Type where
  gate : G
  is : Gates.HasMatrix gate Gate.cnot.mat

/-- It acts on two qubits. -/
theorem Cnot.two {G : Type} [Gates G] [Gates.Matrices G] [Cnot G] : Gates.arity (Cnot.gate : G) = 2 := Cnot.is.1

variable {n s w : ℕ} {G : Type} [Gates G] [Gates.Matrices G]

/-- The CNOT gate from `i` to `j`. -/
@[expose] def Step.cnot [Cnot G] (i j : Fin w) (h : i ≠ j) : Step w G :=
  .gate ⟨Cnot.gate, ![i, j] ∘ Fin.cast Cnot.two, .comp
    (fun a b e => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]) (Fin.cast_injective _)⟩

/-- The inverse of a gate. A measurement is kept; only circuits without measurements are inverted. -/
@[expose] def Step.inv : Step n G → Step n G
  | .gate g => .inverse g
  | .inverse g => .gate g
  | .measure i => .measure i

/-- A measurement is replaced by a CNOT gate to the new qubit `k`. -/
@[expose] def Step.defer [Cnot G] (k : Fin s) : Step n G → Step (n + s) G
  | .measure i => .cnot (i.castAdd s) (k.natAdd n) (by simp [Fin.ext_iff]; omega)
  | g => g.along (Fin.castAddEmb s)

/-- The inverse gates in the reverse order. -/
@[expose] def StepList.inv (C : StepList n G) : StepList n G := C.reverse.map Step.inv

/-- Each measurement is replaced by a CNOT gate to a new qubit; there is one new qubit for each step. -/
@[expose] def StepList.defer [Cnot G] (C : StepList n G) : StepList (n + C.length) G := List.ofFn fun k => C[k].defer k

/-- CNOT gates from the qubits `l` to the qubits `l'`. -/
@[expose] def StepList.cnots [Cnot G] (l l' : List (Fin w)) : StepList w G :=
  (l.zip l').filterMap fun p => if h : p.1 = p.2 then none else some (.cnot p.1 p.2 h)

/-- The qubits `s, …, s + k - 1`. -/
@[expose] def wires (w s k : ℕ) : List (Fin w) := ((List.finRange w).drop s).take k

/-- The number of qubits of `D`, with one new qubit for each step, of which the measurements use theirs. -/
abbrev Device.width (D : Device G) : ℕ := D.adviceQubits + D.zeroQubits + D.circuit.length

/-- `D` on the qubits `e`, as a unitary circuit: the input is copied from `ins`, the circuit is run, the output is
copied to `outs`. -/
@[expose]
def Device.coherent [Cnot G] (D : Device G) (e : Fin D.width ↪ Fin w) (ins outs : List (Fin w)) : StepList w G :=
  let at' (l : List (Fin (D.adviceQubits + D.zeroQubits))) := l.map fun j => e (j.castAdd _)
  .cnots ins (at' D.input) ++ D.circuit.defer.map (Step.along e) ++ .cnots (at' D.output) outs

/-- The same with the input register first and the output register next, as in `Common.QuantumCircuit`. -/
@[expose] def Device.called [Cnot G] (D : Device G) : StepList (D.input.length + D.output.length + D.width) G :=
  D.coherent (Fin.natAddEmb _) (wires _ 0 D.input.length) (wires _ D.input.length D.output.length)

end Density

namespace Common

open Density

variable {G : Type} [Gates G] {a o w k : ℕ} (U : Density.StepList (a + o + w) G)

/-! ## Templates written out with the circuit `U`, which has `a` input, `o` output and `w` other qubits -/

/-- A gate stands as it is; a call is a copy of `U` or of its inverse, on the qubits and the register that it names. -/
@[expose] def Template.Step.WrittenAs {t r n : ℕ} (place : Fin t ⊕ Fin r × Fin w ↪ Fin n) :
    Step t r G → Density.StepList n G → Prop
  | .gate g, l => l = [(Density.Step.gate g).along (.trans .inl place)]
  | .call inv ins outs j, l => ∃ e : Fin (a + o + w) ↪ Fin n,
      .ofFn e = (ins ++ outs).map (place ∘ .inl) ++ List.ofFn (fun i => place (.inr (j, i))) ∧
        l = (bif inv then U.inv else U).map (.along e)
  | _, _ => False

/-- `R` is the template written out. The first `k` qubits of a register are a copy of the advice; the qubits of the
template are measured. A call acts on the qubits that it names, and there are no tests or exchanges; `Common.Copies` is
the form for all templates, in which the calls go through a port, so that a listing is written in linear time. -/
@[expose] def Template.WrittenAs (T : Template G) (R : Routine k G) : Prop :=
  R.copyCount = T.registerCount ∧ k ≤ w ∧
    ∃ (place : Fin T.qubits ⊕ Fin T.registerCount × Fin w ↪ Fin (k * R.copyCount + R.zeroQubits)) (L : List _),
    (∀ j i, i.1 < k → (place (.inr (j, i))).1 = k * j + i) ∧ R.out = .ofFn (place ∘ .inl) ∧
      List.Forall₂ (Step.WrittenAs U place) T.steps L ∧ R.circuit = L.flatten

variable [Gates.Matrices G] [Enc G] {α β : Type}

/-- The text `τ` generates templates. With copies of `C` its complete executions follow `A` as in
`PolyOracleProgram.FollowsOver`. -/
@[expose] def _root_.QL.Alg.FollowsOver (τ : Alg (Ask (Template G) fun _ => List Bool) β) (ε : ℝ) (C : QuantumCircuit G)
    (A : Printed β) : Prop :=
  ∃ s out, ∃ (N : ℕ) (δ : ℝ), N * δ ≤ ε ∧ A C.socket s ∧ ∀ W l y, τ.Shown (askDisplay (·.qubits * 2 + 1) W) l (some y) →
    (s.text.atMost N).Shown (wordsDisplay G δ C s.circuit out W) l (some y)

/-- The same without translation, as in `PolyOracleProgram.Follows`. -/
@[expose]
def _root_.QL.Alg.Follows (τ : Alg (Ask (Template G) fun _ => List Bool) β) (C : QuantumCircuit G)
    (A : Printed β) : Prop :=
  ∃ s out, A C.socket s ∧ ∀ W l y, τ.Shown (askDisplay (·.qubits * 2 + 1) W) l (some y) →
    s.text.Shown (templateDisplay G C s.circuit out W) l (some y)

omit [Gates.Matrices G] in
/-- Where the text asks for the outcomes of a template `T`, the program asks for those of a circuit `R` with
`written T R`, and the answer is handed to the text; coins and records are seen as they are. -/
@[expose] def sentDisplay (written : Template G → Routine k G → Prop) (W : ℕ) :
    Display (Ask (Template G) fun _ => List Bool) (Sight (oracleAndCoin W)) :=
  let D := askDisplay (O := fun _ => List Bool) (fun R : Routine k G => R.out.length * 2 + 1) W
  D.withCalls (Sum.rec (fun n => D.call (.inl n)) fun T l y => ∃ R, written T R ∧ D.call (.inr R) l y)

variable (k) in
/-- The circuit is the template written out with copies of `U`. -/
abbrev copiesDisplay (W : ℕ) : Display (Ask (Template G) fun _ => List Bool) (Sight (oracleAndCoin W)) :=
  sentDisplay (k := k) (·.WrittenAs U) W

variable (k) in
/-- In the format of `oracleAccess (lab σ G)`: told `u` and given `x`, the classical program `P` generates templates
with the property `follows` whatever the given circuit is, and has them run with copies of `U`. This binds the runs on
the advice if the set of gates is standard: if `V` prepares a purification of the advice up to `δ`, then `V⁻¹ C V` is
one of the circuits, and its copies on `r` blank registers have, up to `r δ`, the outcomes of the copies of `C` on the
advice (`Consistency.limit_of_onCopies`). -/
@[expose] def PolyOracleProgram.OnCopies [Enc α] [Enc β] (P : PolyOracleProgram) (u : ℕ) (x : α)
    (follows : Alg (Ask (Template G) fun _ => List Bool) (Option β) → QuantumCircuit G → Prop) : Prop :=
  ∃ τ, (∀ C : QuantumCircuit G, C.WellFormed → C.inputQubits = a → C.outputQubits = o → follows τ C) ∧
    P.Behaves u x (fun _ => ⊤) fun W => τ.Shown (copiesDisplay k U W)

variable (k) in
/-- The templates follow `A` up to the translation. -/
@[expose] def PolyOracleProgram.FollowsOn [Enc α] [Enc β] (P : PolyOracleProgram) (ε : ℝ) (u : ℕ) (x : α)
    (A : Printed (Option β)) : Prop :=
  P.OnCopies k U u x (·.FollowsOver ε · A)

end Common

end QL
