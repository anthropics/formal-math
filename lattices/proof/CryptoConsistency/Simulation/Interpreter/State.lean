/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Commands.Numbers
public import CryptoConsistency.Simulation.Flat.Machine
public import Crypto.Quantum.Gate
import Mathlib.Tactic.DeriveFintype

/-! # The states of the interpreter of the flat machine

A state of the flat machine is a state of numbers and tables (`encode`): memories, register files and windows are
tables, the other records are numbers. The place in the program is part of the finite control. -/

namespace Crypto.Complexity.Interpreter

open Commands Flat Requests

/-- Numbers: the widths of bank and window, the records of links and frames, and scratch: two values (`a`, `b`),
source, destination and count of a loop, a key and a value of a table, a literal, the operands of a request. -/
public inductive Reg : Type where
  | bank | width
  | buf (ν : ℕ) | hostW (ν : ℕ)
  | result (d : ℕ) | bits (d : ℕ) | qubits (d : ℕ) | callerW (d : ℕ)
  | a | b | src | dst | cnt | key | val | lit | opd (j : Fin 3)
deriving DecidableEq

/-- The scratch registers. They hold 0 between two steps. -/
@[expose] public def scratchRegs : List Reg :=
  [.a, .b, .src, .dst, .cnt, .key, .val, .lit] ++ (List.finRange 3).map .opd

/-- Tables: per store memory and registers, per link the host's registers and window, per frame the caller's window, the
running window, and a scratch table in which the next window is built. -/
public inductive Tab : Type where
  | mem (u : ℕ) | areg (u : ℕ) | dreg (u : ℕ)
  | saved (ν : ℕ) | host (ν : ℕ) | caller (d : ℕ)
  | win | new
deriving DecidableEq

/-- The finite control: the place in the program, two words, the outcome of a test, the request (its operands name
counters), the reply, and what the instruction tells the program (`Instruction.taken`). An operation on words is one
transition of this control, which has more than `2 ^ 128` states: the constants of all bounds are that large, their
degrees do not depend on it. -/
public structure Flags (X : Type) : Type where
  pc : X
  (x y : Word := 0)
  flag : Bool := false
  req : Request (Fin 3) := .none
  (reply taken : Bool := false)

public instance {X : Type} [Finite X] : Finite (Flags X) :=
  have : Fintype (Request (Fin 3)) := derive_fintype% _
  .of_injective (fun v => (v.pc, v.x, v.y, v.flag, v.req, v.reply, v.taken))
    fun ⟨_, _, _, _, _, _, _⟩ ⟨_, _, _, _, _, _, _⟩ => by simp

/-- The interpreter's states, for a program with places `X`. -/
public abbrev State (X : Type) : Type := NumState Reg Tab (Flags X)

/-- Its commands. -/
public abbrev Command (X : Type) : Type := Cmd (NumOp Reg Tab (Flags X)) (Flags X)

/-- A memory or a file of data registers as a table. -/
public abbrev wordTab (M : ℕ → Word) (i : ℕ) : ℕ := (M i).toNat

/-- A window as a table: nothing past its width. -/
@[expose] public def winTab (w : Window) (i : ℕ) : ℕ := if i < w.w then w.pos i else 0

/-- The numbers of a flat state. -/
@[expose] public def numbers (s : Flat.State) : Reg → ℕ
  | .bank => s.width | .width => s.win.w
  | .buf ν => (s.link ν).buf | .hostW ν => (s.link ν).host.w
  | .result d => (s.frame d).dst | .bits d => (s.frame d).bits | .qubits d => (s.frame d).qubits
  | .callerW d => (s.frame d).caller.w
  | _ => 0

/-- Its tables. They omit the copy of the input that meters space, which no instruction reads. -/
@[expose] public def tables (s : Flat.State) : Tab → ℕ → ℕ
  | .mem u => wordTab (s.store u).mem
  | .areg u => (s.store u).aregs
  | .dreg u => wordTab (s.store u).regs
  | .saved ν => (s.link ν).regs | .host ν => winTab (s.link ν).host
  | .caller d => winTab (s.frame d).caller
  | .win => winTab s.win
  | .new => fun _ => 0

/-- The state that stands for `s`, with the control `v`. -/
public abbrev encode {X : Type} (v : Flags X) (s : Flat.State) : State X :=
  ⟨v, numbers s, tables s, fun _ => 0, [], [], s.talk⟩

end Crypto.Complexity.Interpreter
