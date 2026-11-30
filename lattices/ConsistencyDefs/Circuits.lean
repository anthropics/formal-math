/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Strings
public import ConsistencyDefs.Turing
public import Mathlib.Analysis.Complex.Norm

/-! # Quantum circuits over the machine's gates, and BQP

Circuits of X, H, S, T, CNOT and Toffoli gates on distinct wires, run on `|x, 0…0⟩`; the first wires hold the output.
The gates' matrices and their placement are those of the machine (`Gate.mat`, `onQubits`). A circuit is described by
words (`QCirc.words`) and their bits (`QCirc.descBits`). -/

namespace Crypto.Complexity

open Computability

/-- A gate on distinct wires among `m`. -/
public structure Placed (m : ℕ) : Type where
  gate : Gate
  wires : Fin gate.numQubits → Fin m
  inj : Function.Injective wires

/-- A circuit: `width` wires (bit `i` of input and output on wire `i`), gates in order. -/
public structure QCirc : Type where
  width : ℕ
  gates : List (Placed width)

/-- The gate's operator on all wires: the machine's matrix, on the gate's wires. -/
@[expose] public noncomputable def Placed.unitary {m : ℕ} (p : Placed m) : QState m := onQubits p.gate.mat p.wires

namespace QCirc

/-- Wires plus gates. -/
@[expose] public def size (C : QCirc) : ℕ := C.width + C.gates.length

/-- The product of the gates' operators, the first gate applied first. -/
@[expose] public noncomputable def operator {m : ℕ} : List (Placed m) → QState m
  | [] => 1
  | p :: ps => operator ps * p.unitary

/-- The word `x, 0…0`: bit `i` of `x` on wire `i` (bits past the width are dropped). -/
@[expose] public def inputWord (m : ℕ) (x : List Bool) : BitVec m := .ofFnLE fun i : Fin m => x.getD i false

/-- The amplitudes of the final state on the basis state `|x, 0…0⟩`. -/
@[expose] public noncomputable def final (C : QCirc) (x : List Bool) : BitVec C.width → ℂ :=
  (operator C.gates).mulVec (Pi.single (inputWord C.width x) 1)

/-- The probability that the first `m` wires then read `y` (a wire past the width reads 0). -/
@[expose] public noncomputable def outProb (C : QCirc) (x : List Bool) {m : ℕ} (y : BitVec m) : ℝ :=
  ∑ z with z.setWidth m = y, ‖C.final x z‖ ^ 2

/-- The probability that wire 0 reads `b`. -/
public noncomputable abbrev prob (C : QCirc) (x : List Bool) (b : Bool) : ℝ := C.outProb x (.ofBool b)

/-! ### Descriptions: a circuit as machine words, numbers in unary -/

/-- The number `i` in unary: `i` words 1, then a word 0. -/
@[expose] public def unary (i : ℕ) : List Word := List.replicate i 1 ++ [0]

/-- Gate opcodes `1…6`; `0` closes the gate list. -/
@[expose] public def gateCode : Gate → Word
  | .x => 1 | .h => 2 | .s => 3 | .t => 4 | .cnot => 5 | .ccx => 6

/-- A gate on the wires `ws`: its opcode, then each wire in unary. -/
@[expose] public def gateWords (g : Gate) (ws : List ℕ) : List Word := gateCode g :: ws.flatMap unary

/-- A circuit: its width in unary, its gates in order, a closing 0. -/
@[expose] public def words (C : QCirc) : List Word :=
  unary C.width ++ C.gates.flatMap (fun p => gateWords p.gate (List.ofFn fun j => p.wires j)) ++ [0]

/-- A circuit's description as a bit string: its words' bits, low bit of word 0 first. -/
@[expose] public def descBits (C : QCirc) : List Bool := bitList (wordsBits C.words (wordBits * C.words.length))

end QCirc

/-! ## The class -/

/-- A Turing machine prints the description of `C n` from `1ⁿ` in polynomial time. -/
@[expose] public def TM2.Uniform (C : ℕ → QCirc) : Prop :=
  Nonempty (Turing.TM2ComputableInPolyTime (fun n : ℕ => List.replicate n true) (id : List Bool → List Bool)
    fun n => (C n).descBits)

open Classical in
/-- BQP: a uniform family of circuits of polynomial size gives the right answer with probability ⅔. -/
@[expose] public def TM2.BQP : Set (Language Bool) :=
  {L | ∃ (C : ℕ → QCirc) (c : ℕ), TM2.Uniform C ∧ (∀ n, (C n).size ≤ poly c n) ∧
    ∀ x : List Bool, 2 / 3 ≤ (C x.length).prob x (decide (x ∈ L))}

end Crypto.Complexity
