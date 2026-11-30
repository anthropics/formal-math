/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Given.Listed
public import QLStatement.Base.Tie.Given.Scripts

/-! TRUSTED. An algorithm that is given a circuit and is told only the lengths of its input. Its templates are written
out by a classical program (`PolyOracleProgram.Unrolls`, `PolyOracleProgram.UnrollsPerCall`), or applied to the qubits
of the machine, each gate as a word over the six gates of the machine (`PolyQuantumProgram.Applies`). -/

public section

namespace QL.Common

open Crypto Density Matrix

variable {G : Type} [Gates G] [Gates.Matrices G] {δ : ℝ}

variable (G δ) in
/-- For each gate a word over the gates of the machine that is within `δ` of it, and a word for the adjoint of this
word. -/
structure WordTable : Type where
  word (inv : Bool) (g : G) : List (Placed (Gates.arity g))
  near (g : G) : Placed.Within δ [⟨g, id, Function.injective_id⟩] (word false g)
  undoes (g : G) : circuitOperator (word true g) = (circuitOperator (word false g))ᴴ

namespace WordTable

variable (W : WordTable G δ)

/-- The acts for the gate `g` or its inverse: the word, on the qubits of `g`. -/
@[expose] def acts {n : ℕ} (inv : Bool) (g : Placed n G) : List QAct :=
  (W.word inv g.gate).map fun p => .gate p.gate fun j => g.qubit (p.qubit j)

/-- The acts `l` spell a step, which is no measurement. -/
@[expose] def Spells {n : ℕ} : Step n G → List QAct → Prop
  | .gate g, l => l = W.acts false g
  | .inverse g, l => l = W.acts true g
  | .measure _, _ => False

/-- The acts `l` run `R` with the outcomes `y`: new qubits are taken, the steps are applied, the qubits `R.out` are
measured, and the qubits are given back. -/
@[expose] def Runs {a : ℕ} (R : Routine a G) (y : List Bool) (l : List QAct) : Prop :=
  ∃ n steps, a * R.copyCount + R.zeroQubits ≤ n ∧ List.Forall₂ W.Spells R.circuit steps ∧ y.length = R.out.length ∧
    l = .fresh 0 n :: steps.flatten ++ List.zipWith (fun i => .read i.1) R.out y ++ [.free n]

/-- The acts that toss a coin with the outcome `x`: Hadamard gates on 64 new qubits, which are measured. -/
@[expose] def tossing (x : Word) : List QAct :=
  .fresh 0 64 :: (List.range 64).map (fun i => .gate .h fun _ => i) ++
    (List.range 64).map (fun i => .read i (x.getLsbD i)) ++ [.free 64]

/-- What the machine does for one event: the number of gates over `G` that it applies, the number of copies of the given
circuit or of its inverse among them, and its own events. -/
structure Part : Type where
  (gates copies : ℕ)
  events : List (Event .empty)

variable [Enc G]

/-- How an event is carried out: a record is passed on, a coin is tossed, and the query for a template is answered by a
run of this template written out, with one copy of `D` or of its inverse for each call. -/
@[expose] def CarriedOut (Z : Glue G) (D : QuantumCircuit G) {V : ℕ} : Event (oracleAndCoin V) → Part → Prop
  | .note x, l => l = ⟨0, 0, [.note x]⟩
  | .call ⟨none, _, x⟩, l => l = ⟨0, 0, (tossing x).map .act⟩
  | .call ⟨some none, q, x⟩,
    l => ∃ T R y acts, IsQuery q T ∧ Copies T D (Z.lines D.inputQubits D.outputQubits D.otherQubits) R ∧
      W.Runs R y acts ∧ x = Common.word V (bitsOf y) ∧ l = ⟨R.circuit.length, T.calls, acts.map .act⟩
  | _, _ => False

/-- The machine carries out an execution in `B`, event by event; the errors of the words add up to at most `ε`, and at
most `Q` copies of `D` and of its inverse are applied. -/
@[expose] def carrying (Z : Glue G) (D : QuantumCircuit G) (Q : ℕ) (ε : ℝ) {V : ℕ} {β : Type}
    (B : Behavior (Sight (oracleAndCoin V)) β) : Behavior (Sight .empty) β := fun l o =>
  ∃ l₀ parts, List.Forall₂ (fun s => W.CarriedOut Z D s.1) l₀ parts ∧ l.map (·.1) = parts.flatMap (·.events) ∧
    (parts.map (·.gates)).sum * δ ≤ ε ∧ (parts.map (·.copies)).sum ≤ Q ∧ B l₀ o

end WordTable

variable [Enc G]

/-- The number of words for the number of a qubit of a circuit of size `s`; it is `1` for `s + 1 < 2 ^ 61`. -/
@[expose] def sizeWords (s : ℕ) : ℕ := ((s + 1).log2 + 3) / 64 + 1

/-- `PolyOracleProgram.Written` FOR A PROGRAM THAT IS NOT TOLD THE ORDERS OF MAGNITUDE. The classical program finds `x`,
in `κ` words, and the listing of `D`, in records of `5 + e` numbers. It is told `κ` and `|D|`, which stands for the
length of the listing and fixes the words of its numbers. The size of the circuits is at most `(N + 1) (|D| + 1)` times
a polynomial in `κ`; on the machine, where a number takes `ω` words, the time has the further factor `ω`. The orders of
magnitude `n` of `N` and `g` of `|D|` fix the format of the queries and the width of the oracle; the program must find
them from `x` and `|D|`. `width` is as in `PolyOracleProgram.Written`, for a number that holds `κ`, `n` and `g`. -/
@[expose] def PolyOracleProgram.Unrolls {α γ : Type} [Enc α] [Enc γ] (P : PolyOracleProgram) (e : ℕ) (Z : Glue G)
    (width : LenExpr) (P₀ : PolyOracleProgram) (x : α) (D : QuantumCircuit G) (σ : QState D.otherQubits) (N : ℕ)
    (E : List (Template G) → Prop) (Φ : PMF (Option γ) → Prop) : Prop :=
  ∀ κ input, Gives κ input x →
    let n := Nat.clog 4 (3 * N + 2 * (κ + 1) + 2)
    let g := Nat.clog 4 (2 ^ ((D.size + 1).log2 + 1) + (κ + 1))
    let ω := numberWords n g + e
    let T := (N + 1) * (D.size + 1) * P.time κ 0
    P.Relays (5 + e) ω P₀ Z D σ κ 0 [κ, D.size] (64 * width.eval (listingLevel (κ + 1) n g)) input
      (input ++ listing (5 + e) (sizeWords D.size + e) D.lines) (fun _ => T) (fun _ => T * ω) (T * ω) E Φ

/-- THE SAME WITH THE TIME AS A SUM. Apart from the gates of `D`, each call that is made costs a polynomial in `κ` PLUS
a constant times the number of qubits of `D`. On the machine, the gates of `D` have the constant factor too, a number
takes `ω` words, and the price of one more call pays for reading `D` and for finding the format; the program halts in
the time for `Q` calls, whatever the oracle answers (a bound for the number of calls is a property `E`). It finds and is
told the same as in `PolyOracleProgram.Unrolls`. The orders of magnitude `n` of `N`, `j` of `κ + n` and `g` of `|D|` fix
`ω`, the widths of oracles and outputs and the length `8 ^ j` below, and `N` serves for this only; the program must find
them from `x` and `|D|`. One number holds `j`, `n`, `g` but not `κ` itself, so `P₀` is run on `x` filled up with zeros
to `8 ^ j` words, which still give `x` (`Expand.gives_rightpad`). -/
@[expose] def PolyOracleProgram.UnrollsPerCall {α γ : Type} [Enc α] [Enc γ] (P : PolyOracleProgram) (e : ℕ) (Z : Glue G)
    (width : LenExpr) (P₀ : PolyOracleProgram) (x : α) (D : QuantumCircuit G) (σ : QState D.otherQubits) (N Q : ℕ)
    (E : List (Template G) → Prop) (Φ : PMF (Option γ) → Prop) : Prop :=
  ∀ κ input, Gives κ input x →
    let n := Nat.clog 8 (N + 1)
    let j := Nat.clog 8 (κ + n)
    let g := Nat.clog 8 (2 ^ ((D.size + 1).log2 + 1) + 8 ^ j)
    let ω := (e + 1) * perCallWords j n g
    let each (s : ℕ) := P.time κ 0 + s
    let time (calls : ℕ) := (calls + 1) * each (2 ^ P.timeExponent * D.size) * ω
    P.Relays (5 + e) ω P₀ Z D σ (8 ^ j) 0 [κ, D.size] (64 * width.eval (perCallLevel j n g))
      (input.rightpad (8 ^ j) 0) (input ++ listing (5 + e) (sizeWords D.size + e) D.lines)
      (fun l => (l.map Template.calls).sum *
        each (2 ^ P.timeExponent * (D.inputQubits + D.outputQubits + D.otherQubits) + D.steps.length))
      (fun l => time (l.map Template.calls).sum) (time Q) E Φ

/-- AN ALGORITHM THAT IS GIVEN THE CIRCUIT `D`, ON THE QUANTUM MACHINE, IN TIME LINEAR IN THE SIZE OF `D`. The program
finds `x` and `D` and is told `κ` and `|D|` as in `PolyOracleProgram.Unrolls`. It halts within `N (|D| + 1)` times a
polynomial in `κ` and `lg |D|` steps (the logarithm pays for addresses, for the length of the words and for the first
stage), holds at most `|D| + 1` times this polynomial qubits, and the law of its output satisfies `Φ`. Whatever `P₀`
executes on `x`, for all answers, the program carries it out, event by event, with one table of words for this input:
each word is within `δ` of its gate, the errors add up to at most `ε`, and at most `Q` copies of `D` and of its inverse
are applied. -/
@[expose] def PolyQuantumProgram.Applies {α γ : Type} [Enc α] [Enc γ] (P : PolyQuantumProgram) (e : ℕ) (Z : Glue G)
    (P₀ : PolyOracleProgram) (x : α) (D : QuantumCircuit G) (Q N : ℕ) (ε : ℝ) (Φ : PMF (Option γ) → Prop) : Prop :=
  ∀ κ input, Gives κ input x →
    let linear := (D.size + 1) * P.time κ (D.size + 1).log2
    let input' := input ++ listing (5 + e) (sizeWords D.size + e) D.lines
    Within P.prog [κ, D.size] input' (N * linear : ℕ) linear (m := P.width κ 0)
      (fun p => ∃ μ, Φ μ ∧ ∀ y, p (Says · y) = (μ (some y)).toReal) ∧
    ∃ δ ≥ 0, ∃ W : WordTable G δ, ∀ B : Behavior (Sight (oracleAndCoin (P₀.width κ 0))) (Option γ),
      QL.Executes _ ⊤ [κ, 0] input P₀.prog B (m := P₀.width κ 0) (orFailure Says) →
      QL.Executes .empty ⊤ [κ, D.size] input' P.prog (W.carrying Z D Q ε B) (m := P.width κ 0) (orFailure Says)

end QL.Common
