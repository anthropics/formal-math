/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoConsistency.Simulation.Requests
public import Crypto.Machine.Store

/-! # The flat machine

The trusted machine without oracles, its call stack taken apart. What the text determines (which program runs, where,
and who called it) is a finite control (`Program`). What depends on the run is a state of numbered records: the
stores, a *link* for each guest, a *frame* for each depth of the call stack. An instruction names the records
that it uses; it makes a request to the bank (`Instruction.request`) and goes on with the reply (`Instruction.run`). -/

namespace Crypto.Complexity.Flat

open Prog Requests Function

/-! ## States -/

/-- A window: how many qubits the running program owns, and their positions in the bank. -/
public structure Window : Type where
  pos : ℕ → ℕ := fun _ => 0
  w : ℕ := 0

/-- The window with the block `b 0, …, b (k - 1)` before its own qubits (as `Act.lend`). -/
@[expose] public def Window.lend (x : Window) (k : ℕ) (b : ℕ → ℕ) : Window :=
  ⟨fun i => if i < k then b i else x.pos (i - k), k + x.w⟩

/-- What the entry of a guest records for the code that answers its names. -/
public structure Link : Type where
  /-- the address to which queries go -/
  buf : ℕ := 0
  /-- the window of the host -/
  host : Window := {}
  /-- the address registers of the host, among them the bits of queries and answers -/
  regs : ℕ → ℕ := fun _ => 0

/-- What a call records for its return (as `StackFrame`). -/
public structure CallRecord : Type where
  /-- the address and the bits of the result, the qubits that the call took -/
  (dst bits qubits : ℕ := 0)
  /-- the window of the caller -/
  caller : Window := {}

/-- A state: the running window, the records, the width of the bank and the dialogue with it. -/
public structure State : Type where
  win : Window
  store : ℕ → Store
  link : ℕ → Link
  frame : ℕ → CallRecord
  width : ℕ
  talk : Dialogue

namespace State

variable (s : State)

/-- Store `u` changed by `f`. -/
@[expose] public def upd (u : ℕ) (f : Store → Store) : State := { s with store := update s.store u (f (s.store u)) }

/-- A call at depth `d`: the frame is recorded, the bank grows and the window becomes `x`. -/
@[expose] public def push (d dst bits qubits : ℕ) (x : Window) : State :=
  { s with frame := update s.frame d ⟨dst, bits, qubits, s.win⟩, width := s.width + qubits, win := x }

/-- The qubits that store `u` grants to a guest with the frame registers `fr`. -/
@[expose] public def granted (u : ℕ) (fr : Callee.Frame) : ℕ := fr.k.elim 0 (s.store u).aregs

/-- Guest `ν` linked from the registers of its host `u` (arguments as in `Instruction.enter`). -/
@[expose] public def noteLink (u ν : ℕ) (fr : Callee.Frame) (r : ℕ) : State :=
  let reg := (s.store u).aregs
  { s with link := update s.link ν ⟨reg r + reg fr.ℓ + reg fr.n, s.win, reg⟩ }

/-- The window has the indices `ix`, at distinct positions. -/
@[expose] public def Holds {k : ℕ} (ix : Fin k → ℕ) : Prop :=
  (∀ j, ix j < s.win.w) ∧ Injective fun j => s.win.pos (ix j)

/-- The start (as `Cfg.start`): store 0 holds parameters and input, there is no qubit, and the events `es` are to
come. -/
@[expose] public def start (ps : List ℕ) (x : List Word) (es : Comp.Trace noOracle) : State where
  win := ⟨id, 0⟩
  store u := if u = 0 then .start ps x else {}
  link _ := {}
  frame _ := {}
  width := 0
  talk := { events := es }

end State

/-! ## Instructions -/

/-- Instructions: the machine's own on store `u`, without their targets; calls and the return, with their records. -/
public inductive Instruction : Type where
  | atom (u : ℕ) (a : Atom)
  | aje (u a b : ℕ)
  | jmp
  | jz (u c : ℕ)
  | qgate (u : ℕ) (g : Gate) (rs : Fin g.numQubits → ℕ)
  | measure (u d a : ℕ)
  /-- at depth `d`, store `g` asks the query at register `r` and code in store `u` answers; the registers `i` and `o`
  of link `ν` hold the bits of query and answer -/
  | call (g u ν d i o r : ℕ)
  /-- the coherent call -/
  | qcall (g ν d i o r : ℕ)
  /-- at depth `d`, store `u` calls a guest, which gets store and link `ν`; `r` is the register of the buffer -/
  | enter (u ν d : ℕ) (fr : Callee.Frame) (r : ℕ)
  /-- the program in store `u` has halted: its result goes to store `g`, which called it at depth `d` -/
  | ret (u g d : ℕ)

namespace Instruction

variable (s : State)

open Classical in
/-- What an instruction requests of the bank. -/
@[expose] public noncomputable def request : Instruction → Request ℕ
  | qgate u g rs =>
    if s.Holds fun j => (s.store u).aregs (rs j) then .gate g fun j => s.win.pos ((s.store u).aregs (rs j)) else .none
  | measure u _ r =>
    if s.Holds fun _ : Fin 1 => (s.store u).aregs r then .meas (s.win.pos ((s.store u).aregs r)) else .none
  | enter u _ _ fr _ => .resize (s.width + s.granted u fr)
  | ret _ _ d => .resize (s.width - (s.frame d).qubits)
  | _ => .none

/-- What it tells the control: a jump is taken, the block of a coherent call fits the window. -/
@[expose] public def taken : Instruction → Bool
  | aje u a b => (s.store u).aregs a = (s.store u).aregs b
  | jz u c => (s.store u).regs c = 0
  | qcall g ν _ i o r =>
    let k := (s.link ν).regs i + (s.link ν).regs o
    0 < k ∧ (s.store g).aregs r + k ≤ s.win.w
  | _ => false

/-- What it does to all but the dialogue, given the reply `m`. -/
@[expose] public def act (m : Bool) : Instruction → State
  | atom u a => s.upd u a.act
  | measure u d _ => s.upd u (·.setBit d m)
  | call g u ν d i o r =>
    let G := s.store g; let L := s.link ν; let v := G.aregs r
    (s.push d (v + words (L.regs i)) (L.regs o) 0 L.host).upd u (·.write L.buf (toWords (readBits G.mem v (L.regs i))))
  | qcall g ν d i o r =>
    let L := s.link ν
    if (qcall g ν d i o r).taken s then
      s.push d 0 0 0 (L.host.lend (L.regs i + L.regs o) fun j => s.win.pos ((s.store g).aregs r + j))
    else s
  | enter u ν d fr r =>
    let H := s.store u; let v := H.aregs r; let ℓ := H.aregs fr.ℓ; let k := s.granted u fr
    ((s.noteLink u ν fr r).push d (v + ℓ) (wordBits * H.aregs fr.n) k ⟨(s.width + ·), k⟩).upd ν
      fun _ => H.guest v ℓ (H.aregs fr.lv)
  | ret u g d =>
    let f := s.frame d
    State.upd { s with win := f.caller, width := s.width - f.qubits } g
      (·.write f.dst (toWords ((s.store u).result f.bits)))
  | _ => s

/-- A bound on the memory cells that an instruction copies; for a store instruction, its charge. -/
@[expose] public def moved : Instruction → ℕ
  | atom u a => a.cost (s.store u)
  | call _ _ ν _ i .. => (s.link ν).regs i / 64
  | enter u _ _ fr _ => (s.store u).aregs fr.ℓ
  | ret _ _ d => (s.frame d).bits / 64
  | _ => 0

/-- The state after the instruction, on the reply that the dialogue gives. -/
@[expose] public noncomputable def run (ι : Instruction) : State :=
  { ι.act s (s.talk.reply (ι.request s)) with talk := s.talk.ask (ι.request s) }

/-- The request may be made first: an instruction does not read the dialogue. -/
public theorem act_asked (ι : Instruction) : let s' := { s with talk := s.talk.ask (ι.request s) }
    ι.act s' (s.talk.reply (ι.request s)) = ι.run s ∧ ι.taken s' = ι.taken s ∧ ι.moved s' = ι.moved s := by
  cases ι
  case qcall => exact ⟨(apply_ite (fun s' : State => ({ s' with talk := _ } : State)) _ (s.push ..) s).symm, rfl, rfl⟩
  all_goals exact ⟨rfl, rfl, rfl⟩

/-- The width that is recorded is that of the bank. -/
public theorem widthAfter_request (ι : Instruction) : (ι.request s).widthAfter s.width = (ι.run s).width := by
  cases ι <;> simp only [request, run, act] <;> (try split) <;> rfl

/-- Words move between two stores, not within one. -/
@[expose] public def Apart : Instruction → Prop
  | call g u .. | enter u g .. | ret u g _ => u ≠ g
  | _ => True

end Instruction

/-! ## Programs and their runs -/

/-- A program: finitely many places, an instruction at each but those where it has halted, and the place to go on. -/
public structure Program : Type 1 where
  {Place : Type}
  [finite : Fintype Place]
  first : Place
  instr : Place → Option Instruction
  next : Place → (taken : Bool) → Place
  apart : ∀ {x ι}, instr x = some ι → ι.Apart

attribute [instance] Program.finite

/-- From place `x` and state `s` the program halts in `s'`, through states in `ok`; `k` counts the steps and the cells
moved. -/
public inductive Program.Runs (F : Program) (ok : State → Prop) : F.Place → State → ℕ → State → Prop where
  | halt {x : F.Place} {s : State} (halted : F.instr x = none) (good : ok s) : Runs F ok x s 0 s
  | step {x : F.Place} {s : State} {ι k s'} (instr : F.instr x = some ι) (good : ok s)
      (rest : Runs F ok (F.next x (ι.taken s)) (ι.run s) k s') : Runs F ok x s (ι.moved s + 1 + k) s'

/-- A run starts and ends in `ok`. -/
public theorem Program.Runs.good {F : Program} {ok x s k s'} (h : F.Runs ok x s k s') : ok s ∧ ok s' := by
  induction h with
  | halt _ good => exact ⟨good, good⟩
  | step _ good _ ih => exact ⟨good, ih.2⟩

end Crypto.Complexity.Flat
