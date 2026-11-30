/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Encodings

/-! Circuits over any set of gates; Boolean circuits of fan-in two. -/

@[expose] public section

namespace QL

/-- A wire: an input, the output of a gate, or a constant. -/
inductive Circuit.Wire : Type
  | input (i : ℕ)
  | gate (j : ℕ)
  | const (b : Bool)
deriving @[expose] DecidableEq

/-- A circuit: the number of inputs, the gates with their operands in the order of evaluation, the output wires. -/
structure Circuit (G : Type) : Type where
  inputs : ℕ
  gates : List (G × List Circuit.Wire)
  outputs : List Circuit.Wire

namespace Circuit

/-- The value on a wire, for the constants `cst b`, the inputs `x` and the values `v` of the gates so far; a wire
that does not exist has the value of `false`. -/
def Wire.value {α : Type} (cst : Bool → α) (x v : List α) : Wire → α
  | .input i => x.getD i (cst false)
  | .gate j => v.getD j (cst false)
  | .const b => cst b

/-- The wire exists when there are `n` inputs and `m` gates. -/
def Wire.Below (n m : ℕ) : Wire → Prop
  | .input i => i < n
  | .gate j => j < m
  | .const _ => True

variable {G α : Type} (C : Circuit G)

/-- The values of all gates, a gate `g` computing `op g` of the values of its operands. -/
def values (op : G → List α → α) (cst : Bool → α) (x : List α) : List α :=
  C.gates.foldl (fun v g => v ++ [op g.1 (g.2.map (Wire.value cst x v))]) []

/-- The values of the output wires. -/
def evalWith (op : G → List α → α) (cst : Bool → α) (x : List α) : List α :=
  C.outputs.map (Wire.value cst x (C.values op cst x))

/-- Operands are inputs, earlier gates or constants, a gate `g` has `fanIn g` operands, and the output wires exist. -/
structure WellFormed (fanIn : G → ℕ) : Prop where
  gates : ∀ j (h : j < C.gates.length), C.gates[j].2.length = fanIn C.gates[j].1 ∧
    ∀ w ∈ C.gates[j].2, w.Below C.inputs j
  outs : ∀ w ∈ C.outputs, w.Below C.inputs C.gates.length

/-- The number of gates. -/
abbrev card : ℕ := C.gates.length

/-- The number of inputs, gates and outputs. -/
def size : ℕ := C.inputs + C.card + C.outputs.length

end Circuit

/-- A Boolean function of two arguments, by its values at `00, 01, 10, 11`. -/
abbrev BinaryGate : Type := Bool × Bool × Bool × Bool

/-- The value at `(a, b)`. -/
def BinaryGate.value (g : BinaryGate) (a b : Bool) : Bool :=
  bif a then bif b then g.2.2.2 else g.2.2.1 else bif b then g.2.1 else g.1

/-- An operation of two arguments as an operation on the list of the operands. -/
def Circuit.binary {G α : Type} (d : α) (op : G → α → α → α) (g : G) (l : List α) : α := op g (l.getD 0 d) (l.getD 1 d)

/-- Boolean circuits with gates of fan-in two. -/
abbrev BoolCircuit : Type := Circuit BinaryGate

namespace BoolCircuit

variable (C : BoolCircuit)

/-- The output on the input `x`. -/
def eval (x : List Bool) : List Bool := C.evalWith (Circuit.binary false BinaryGate.value) id x

/-- `C` is a circuit `{0,1}^n → {0,1}^m`. -/
structure Has (n m : ℕ) : Prop where
  wellFormed : C.WellFormed fun _ => 2
  inputs : C.inputs = n
  outs : C.outputs.length = m

end BoolCircuit

/-- Wires as members of a sum. -/
def Circuit.Wire.toSum (w : Circuit.Wire) : ℕ ⊕ ℕ ⊕ Bool :=
  match w with | .input i => .inl i | .gate j => .inr (.inl j) | .const b => .inr (.inr b)

/-- A wire is written as its member of the sum. -/
instance Circuit.Wire.instEnc : Enc Circuit.Wire := ⟨fun w => enc w.toSum⟩

/-- The number of inputs is written in unary. -/
instance {G : Type} [Enc G] : Enc (Circuit G) := ⟨fun C => enc (unary C.inputs, C.gates, C.outputs)⟩

namespace Circuit

variable {G : Type} (C : Circuit G)

/-- All gates satisfy `P`. -/
def All (P : G → Prop) : Prop := ∀ g ∈ C.gates, P g.1

end Circuit

/-- `¬(a ∧ b)` -/
def BinaryGate.nand : BinaryGate := (true, true, true, false)

namespace BoolCircuit

variable (C : BoolCircuit)

/-- All gates are NAND gates. -/
abbrev IsNand : Prop := C.All (· = .nand)

end BoolCircuit

end QL
