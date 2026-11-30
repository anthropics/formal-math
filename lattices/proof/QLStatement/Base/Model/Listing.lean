/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Model.Access
public import PaperDetails.Common.Strings

/-! TRUSTED. The quantum algorithms of papers 2 and 3 (Sections 19.1 and 2.1) on the machine: a classical program writes
circuits into words, gate by gate, and an oracle runs them on fresh qubits and on copies of the advice. A call costs the
words of the query and of the answer and two steps, so that reading, writing and applying a gate take a number of steps
that is proportional to the words of a record. -/

public section

namespace QL.Common

open Crypto Density

/-! ## Circuits in words

A circuit is a list of lines of numbers. The first number tells the kind of the line. 1: a gate; 2: the inverse of a
gate; 3: a measurement; 4: the lengths of the registers; 5: a qubit that is measured at the end;
6: an input qubit (`Density.Device.lines`). A record that begins with 0 is skipped, and a query whose first word is 6 is
continued by the next one. -/

/-- The numbers `v`, each in `ω` words. -/
@[expose] def numbers (ω : ℕ) (v : List ℕ) : List Word := v.flatMap fun x => toWords (BitVec.ofNat (64 * ω) x)

/-- The words consist of records of `ρ` numbers. A record that begins with `0` is skipped; the others begin with the
given lines. -/
inductive Lists (ρ ω : ℕ) : List Word → List (List ℕ) → Prop
  | nil : Lists ρ ω [] []
  | skip {r ws l} : r.length = ρ * ω → numbers ω [0] <+: r → Lists ρ ω ws l → Lists ρ ω (r ++ ws) l
  | line {r ws l v} : r.length = ρ * ω → numbers ω v <+: r → (∀ x ∈ v, x < 2 ^ (64 * ω)) →
      Lists ρ ω ws l → Lists ρ ω (r ++ ws) (v :: l)

/-- The records of the lines, filled up with zeros. -/
@[expose] def listing (ρ ω : ℕ) (l : List (List ℕ)) : List Word := l.flatMap fun v => (numbers ω v).rightpad (ρ * ω) 0

variable {G : Type} [Gates G] [Enc G]

/-- The number of a gate: its string, read in binary. -/
@[expose] def gateNumber (g : G) : ℕ := natOfBits (bitsOf g)

/-- A gate (`1`) or its inverse (`2`): the number of the gate and the numbers `e` of its qubits. -/
@[expose] def gateLine {n : ℕ} (inv : Bool) (e : Fin n → ℕ) (g : Placed n G) : List ℕ :=
  (bif inv then 2 else 1) :: gateNumber g.gate :: List.ofFn (e ∘ g.qubit)

/-- The measurement of the qubit `i`. -/
@[expose, simp] def measureLine (i : ℕ) : List ℕ := [3, 0, i]

/-- A gate, the inverse of a gate, or a measurement. -/
@[expose] def stepLine {n : ℕ} : Step n G → List ℕ
  | .gate g => gateLine false Fin.val g
  | .inverse g => gateLine true Fin.val g
  | .measure i => measureLine i

/-- The lengths of the registers (`4`), then the steps. -/
@[expose] def QuantumCircuit.lines (C : QuantumCircuit G) : List (List ℕ) :=
  [4, 0, C.inputQubits, C.outputQubits, C.otherQubits] ::
    C.steps.map (Sum.elim (gateLine false Fin.val) fun i => measureLine i.1)

/-- The numbers of copies and of further qubits (`4`), the qubits that are measured at the end (`5`), the steps. -/
@[expose] def _root_.QL.Density.Routine.lines {a : ℕ} (R : Routine a G) : List (List ℕ) :=
  [4, 0, R.copyCount, R.zeroQubits] :: R.out.map ([5, 0, ·.1]) ++ R.circuit.map stepLine

/-- The number of qubits, gates and measurements, those at the end included, which the papers do not count. -/
@[expose]
def _root_.QL.Density.Routine.size {a : ℕ} (R : Routine a G) : ℕ :=
  a * R.copyCount + R.zeroQubits + R.circuit.length + R.out.length

/-! ## Programs that have circuits run -/

variable {a W : ℕ} (ρ ω : ℕ) (σ : QState a)

/-- The query is a part of a listing that the next query continues: its first word is `6`. -/
@[expose] def continued (q : BitVec W) : Bool := (toWords q).head? == some 6

/-- The queries, the latest first, list `R` in parts. All but the latest one are continued, and their first records do
not count. There are at least as many words as `R` has qubits, and an answer has room for the outcomes. -/
@[expose] def IsListing : List (BitVec W) → Routine a G → Prop
  | [], _ => False
  | q :: ps, R => ¬continued q ∧ (∀ p ∈ ps, continued p) ∧
      Lists ρ ω (ps.reverse.flatMap (fun p => (toWords p).drop (ρ * ω)) ++ toWords q) R.lines ∧
      a * R.copyCount + R.zeroQubits ≤ words W * (ps.length + 1) ∧ R.out.length ≤ W

/-- The parts that wait for their continuation after the exchanges `l`, the latest first. -/
@[expose] def waiting (l : List (BitVec W × BitVec W)) : List (BitVec W) := (l.map (·.1)).takeWhile continued

variable [Gates.Matrices G]

variable (G) in
/-- The oracle runs the circuit whose listing is completed on fresh copies of `σ`; the answer begins with the
outcomes. -/
@[expose] def RunsListed (K : AnswerLaw W) : Prop :=
  ∀ t q (R : Routine a G), IsListing ρ ω (q :: waiting t.base.log) R → ∀ y : List Bool, y.length = R.out.length →
    (K t q).toOuterMeasure {r | y <+: bitList r} = .ofReal (R.prob σ (· = y))

variable (G) in
/-- In the exchanges `t`, the latest first, the answer that follows a complete listing begins with outcomes that have
positive probability. -/
@[expose] def Possible (t : Transcript (oracleAndCoin W)) : Prop := ∀ q r l, (q, r) :: l <:+ t.base.log →
  ∀ R : Routine a G, IsListing ρ ω (q :: waiting l) R → 0 < R.prob σ (· <+: bitList r)

/-- A QUANTUM ALGORITHM in the sense of the papers. Told `ps`, the classical program halts on `input` within `T` steps,
whatever the oracle on `W` bits answers. There is an oracle that runs circuits; with each such oracle the queries list
circuits, one after the other, their list (the latest first) and the steps of the run are in `E`, and the law of the
output, which has `m` bits, satisfies `Φ`. -/
structure HasRun {γ : Type} [Enc γ] (P : Prog (Adjoin (Adjoin Empty)) Empty) (ps : List ℕ) (input : List Word)
    (W m T : ℕ) (E : List (Routine a G) → ℕ → Prop) (Φ : PMF (Option γ) → Prop) : Prop where
  halts : HaltsWith (oracleAndCoin W) P ps T input
  oracle : ∃ K : AnswerLaw W, RunsListed G ρ ω σ K
  asks : ∀ K : AnswerLaw W, RunsListed G ρ ω σ K → K.law.prob (m := m) P ps T input
    (fun r => ∃ parts l, r.side.base.log = parts.flatten ∧
      List.Forall₂ (fun es R => IsListing ρ ω (es.map (·.1)) R) parts l ∧ E l r.cost) = 1
  output : ∀ K : AnswerLaw W, RunsListed G ρ ω σ K →
    ∃ μ, Φ μ ∧ ∀ y, K.law.prob (m := m) P ps T input (Says ·.out y) = μ (some y)

/-! ## From coherent calls to circuits -/

/-- One number that tells `κ`, `n` and `g`, if `2 κ + 2 ≤ 4 ^ n` and `κ < 4 ^ g`: the lengths of the machine are
expressions in one number (`LenExpr`). -/
@[expose] def listingLevel (κ n g : ℕ) : ℕ := 4 ^ n + 2 * 4 ^ g + (2 * κ + if g < n then 1 else 0)

/-- The number of words that hold the numbers below `4 ^ (n + g + 2)`; it is `1` for `n + g < 30`. -/
@[expose] def numberWords (n g : ℕ) : ℕ := (n + g + 2) / 32 + 1

/-- One number that holds `j`, `n` and `g`, if `j ≤ g` and `n ≤ 8 ^ j`. -/
@[expose] def perCallLevel (j n g : ℕ) : ℕ := 32 * 8 ^ g + (8 * 8 ^ j + n)

/-- The number of words that hold the numbers below `8 ^ (j + n + g + 4)`; it is `1` for `j + n + g < 18`. -/
@[expose] def perCallWords (j n g : ℕ) : ℕ := (3 * (j + n + g) + 12) / 64 + 1

/-- `R` is the template `T` written out for the circuit `D`. Its qubits are a copy of the advice for each register, a
port for the input and the output of `D`, the wires of `T`, which are measured, and, for the tests, as many further
qubits as the advice has, plus one. A gate stands as its line. A call `s` stands as the gates of `D` (or their inverses
in reverse order) on the port and the copy of its register, between the lines `(Z s).1` and `(Z s).2`; a test or an
exchange as these lines alone. The outcomes are those of `T`, whatever the advice is. -/
structure Copies (T : Template G) (D : QuantumCircuit G) (Z : Template.Step T.qubits T.registerCount G →
    List (List ℕ) × List (List ℕ))
    (R : Routine D.otherQubits G) : Prop where
  registers : R.copyCount = T.registerCount
  qubits : R.zeroQubits = D.inputQubits + D.outputQubits + T.qubits + (D.otherQubits + 1)
  measured : R.out.map Fin.val =
    .ofFn fun i : Fin T.qubits => D.otherQubits * T.registerCount + (D.inputQubits + D.outputQubits + i)
  steps : R.circuit.map stepLine = T.steps.flatMap fun s => match s with
    | .gate g => [gateLine false (fun i => D.otherQubits * T.registerCount + (D.inputQubits + D.outputQubits + i)) g]
    | .call inv _ _ k => (Z s).1 ++ (bif inv then D.gates.reverse else D.gates).map (gateLine inv fun q =>
        if q < D.inputQubits + D.outputQubits then D.otherQubits * T.registerCount + q
          else D.otherQubits * k + (q - (D.inputQubits + D.outputQubits))) ++ (Z s).2
    | _ => (Z s).1 ++ (Z s).2
  outcomes : ∀ (σ : D.State) (y : BitVec T.qubits), R.prob σ.1 (· = .ofFn fun i : Fin T.qubits => y[i]) =
    T.probWithState D σ y

variable (G) in
/-- What is written around the copies of a circuit whose registers have the lengths `a`, `o`, `w`, and for tests and
exchanges: NOT, CNOT and Toffoli gates that depend on the step only and serve for every circuit and every template.
Their number is linear in the number of qubits of the circuit. -/
structure Glue : Type where
  lines (a o w : ℕ) {t r : ℕ} : Template.Step t r G → List (List ℕ) × List (List ℕ)
  flips : ∀ a o w t r (s : Template.Step t r G), ∀ v ∈ (lines a o w s).1 ++ (lines a o w s).2,
    ∃ c ∈ [Gate.x, .cnot, .ccx], ∃ g : G, Gates.HasMatrix g c.mat ∧ [1, gateNumber g] <+: v
  linear : ∀ a o w t r (s : Template.Step t r G), (Template.mk t r [(1, [s])]).WellFormed a o →
    ((lines a o w s).1 ++ (lines a o w s).2).length ≤ 6 * (a + o + w + 1)
  sound : ∀ (D : QuantumCircuit G) (T : Template G), D.WellFormed → T.WellFormed D.inputQubits D.outputQubits → ∃ R,
    Copies T D (lines D.inputQubits D.outputQubits D.otherQubits) R

end QL.Common
