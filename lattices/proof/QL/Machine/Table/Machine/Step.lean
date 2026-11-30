/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Machine.Table.Action
public import QL.Data.Index.Words

/-! # The classical control of the trusted machine, on finite data

A program is a table of texts; registers and memory are lists of (place, content), the latest first. `step T M a s` is
one transition and `s.action T` what it does to qubits; `a` is the answer from outside, and `M` bounds the lengths of
blocks that are copied. -/

public section

namespace QL.ProgramTable

open Crypto

instance : Enc.Injective Kind := ⟨fun t t' h => by cases t <;> cases t' <;> first | rfl | exact absurd h (by decide)⟩

attribute [fields] encPort encIns

/-- The content of place `a`. -/
@[expose] def get {α : Type} (l : List (ℕ × α)) (z : α) (a : ℕ) : α := (l.lookup a).getD z

/-- `ws` written at `d, d + 1, …` -/
@[expose] def put {α : Type} (l : List (ℕ × α)) (d : ℕ) (ws : List α) : List (ℕ × α) := (ws.zipIdx d).map Prod.swap ++ l

/-- A length, cut at `M`. -/
@[expose] def cap (M a : ℕ) : ℕ := min a M

/-- A store. -/
structure Memory : Type where
  regs : List (ℕ × Word)
  aregs : List (ℕ × ℕ)
  mem : List (ℕ × Word)
  deriving Enc

/-- Data registers. -/
@[expose] def Memory.reg (S : Memory) (d : ℕ) : Word := get S.regs 0 d
/-- Address registers. -/
@[expose] def Memory.areg (S : Memory) (d : ℕ) : ℕ := get S.aregs 0 d
/-- Memory. -/
@[expose] def Memory.word (S : Memory) (d : ℕ) : Word := get S.mem 0 d
/-- Set a data register. -/
@[expose] def Memory.setR (S : Memory) (d : ℕ) (x : Word) : Memory := ⟨(d, x) :: S.regs, S.aregs, S.mem⟩
/-- Set an address register. -/
@[expose] def Memory.setA (S : Memory) (d x : ℕ) : Memory := ⟨S.regs, (d, x) :: S.aregs, S.mem⟩
/-- Write into memory. -/
@[expose] def Memory.write (S : Memory) (d : ℕ) (ws : List Word) : Memory := ⟨S.regs, S.aregs, put S.mem d ws⟩
/-- The store at the start. -/
@[expose] def Memory.start (ps : List ℕ) (input : List Word) : Memory := ⟨[], put [] 1 ps, put [] 0 input⟩
/-- The words that spell `n` bits from `v` on. -/
@[expose] def Memory.block (S : Memory) (v n : ℕ) : List Word := toWords (readBits S.word v n)

/-- What an instruction that is not a call does to the store; a measurement reads `bit`. -/
@[expose] def Instruction.act (i : Instruction) (M : ℕ) (bit : Word) (S : Memory) : Memory :=
  if i.kind = .const then S.setR i.a i.word else
  if i.kind = .op then S.setR i.a (i.op.eval (S.reg i.b) (S.reg i.c)) else
  if i.kind = .aset then S.setA i.a (S.reg i.b).toNat else
  if i.kind = .aget then S.setR i.a (BitVec.ofNat wordBits (S.areg i.b)) else
  if i.kind = .aadd then S.setA i.a (S.areg i.a + (S.reg i.b).toNat) else
  if i.kind = .asub then S.setA i.a (S.areg i.a - (S.reg i.b).toNat) else
  if i.kind = .acopy then S.setA i.a (S.areg i.b) else
  if i.kind = .ald then S.setA i.a (wordsNum (readWords S.word (S.areg i.b) (cap M (S.areg i.c)))) else
  if i.kind = .ld then S.setR i.a (S.word (S.areg i.b)) else
  if i.kind = .st then S.write (S.areg i.a) [S.reg i.b] else
  if i.kind = .measure then S.setR i.a bit else S

/-- The next position. -/
@[expose] def Instruction.next (i : Instruction) (S : Memory) (pc : ℕ) : ℕ :=
  if i.kind = .aje then if S.areg i.a = S.areg i.b then i.c else pc + 1 else
  if i.kind = .jmp then i.a else
  if i.kind = .jz then if S.reg i.a = 0 then i.b else pc + 1 else pc + 1

/-- An activation: text, position, the number of qubits that it names, and the numbers of its store, of the record
that tells its names and of its window. -/
structure Active : Type where
  (k pc w u l p : ℕ := 0)
  deriving Enc

/-- At the next position. -/
@[expose] def Active.next (t : Active) : Active := { t with pc := t.pc + 1 }

/-- A host's record of its guest: the ports of the names, where the queries go, and the host. -/
structure Caller : Type where
  ws : List Port := []
  buf : ℕ := 0
  host : Active := {}
  deriving Enc

/-- A stack frame: who goes on, where the result goes, the stores and qubits that are freed. -/
structure Waiting : Type where
  caller : Active
  (dst bits stores qubits : ℕ)
  deriving Enc

/-- A window: the qubits from `v` on if `b = 0`; else `b` qubits of window `g` from `v` on, then window `h`. -/
structure Pane : Type where
  (b v g h : ℕ := 0)
  deriving Enc

/-- A configuration: the activation, the qubits in use, the stack frames, the stores, and all records and windows
that have been made. Record 0 stands for the world outside. -/
structure Config : Type where
  a : Active
  top : ℕ
  stack : List Waiting
  stores : List Memory
  callers : List Caller
  panes : List Pane
  deriving Enc

/-- The position. -/
abbrev Config.pc (s : Config) : ℕ := s.a.pc

/-- The store number `u`. -/
@[expose] def storeAt (l : List Memory) (u : ℕ) : Memory := l.getD u ⟨[], [], []⟩

/-- The store of the running text. -/
@[expose] def Config.S (s : Config) : Memory := storeAt s.stores s.a.u

/-- `ws` written at `d` in the store number `u`. -/
@[expose] def writeTo (l : List Memory) (u d : ℕ) (ws : List Word) : List Memory := l.set u ((storeAt l u).write d ws)

/-- The configuration at the start of text `k`. -/
@[expose]
def Config.start (k : ℕ) (ps : List ℕ) (input : List Word) : Config := ⟨{ k }, 0, [], [.start ps input], [{}], [{}]⟩

/-- The current instruction. -/
@[expose] def Config.ins (T : Table) (s : Config) : Option Instruction := (T.getD s.a.k [])[s.pc]?

/-- The main program has halted. -/
@[expose] def Config.Fin (T : Table) (s : Config) : Prop := s.ins T = none ∧ s.stack = []

/-- A name and a record: if the host has handed the name on, the name and the record of the host. -/
@[expose] def hop (L : List Caller) (y : ℕ × ℕ) : ℕ × ℕ :=
  let F := L.getD y.2 {}
  if y.2 = 0 ∨ (F.ws.getD y.1 {}).pass = 0 then y else ((F.ws.getD y.1 {}).pass - 1, F.host.l)

/-- Where a call of the name `o` by the running text ends: the name there and the record. -/
@[expose] def Config.way (s : Config) (o : ℕ) : ℕ × ℕ := (hop s.callers)^[s.callers.length] (o, s.a.l)

/-- The port and the record of the host that serves a call of `o`; none if the world outside answers. -/
@[expose] def Config.port (s : Config) (o : ℕ) : Option (Port × Caller) :=
  let y := s.way o
  let F := s.callers.getD y.2 {}
  if y.2 = 0 then none else some (F.ws.getD y.1 {}, F)

/-- The name and the place of the query, if the next transition is a call that the world outside answers. -/
@[expose] def Config.pending (T : Table) (s : Config) : Option (ℕ × ℕ) :=
  (s.ins T).bind fun i => if i.kind = .callName ∧ s.port i.a = none then some ((s.way i.a).1, s.S.areg i.b) else none

/-- On to position `t` with the store `S`. -/
@[expose] def Config.advance (s : Config) (S : Memory) (t : ℕ) : Config :=
  { s with a := { s.a with pc := t }, stores := s.stores.set s.a.u S }

/-- The return of a text that has halted. -/
@[expose] def Config.back (M : ℕ) (s : Config) : Config :=
  match s.stack with
  | d :: stack =>
    { s with
      a := d.caller, top := s.top - d.qubits, stack
      stores := writeTo (s.stores.take (s.stores.length - d.stores)) d.caller.u d.dst
        (s.S.block (s.S.areg 0) (cap (64 * M) d.bits)) }
  | [] => s

/-- The call of the name `o` on the buffer at `v`; there are `L` texts. -/
@[expose] def Config.call (L M : ℕ) (a : ℕ × List Word) (o v : ℕ) (s : Config) : Config :=
  match s.port o with
  | some (x, F) =>
    { s with
      a := { F.host with k := min x.text L, pc := 0 }
      stack := ⟨s.a.next, v + words x.queryWidth, x.answerWidth, 0, 0⟩ :: s.stack
      stores := writeTo s.stores F.host.u F.buf (s.S.block v (cap M x.queryWidth)) }
  | none => s.advance (s.S.write (v + a.1) a.2) (s.pc + 1)

/-- The coherent call of the name `o` on the own qubits from `v` on; no word is copied. -/
@[expose] def Config.qcall (L o v : ℕ) (s : Config) : Config :=
  match s.port o with
  | some (x, F) =>
    let b := x.queryWidth + x.answerWidth
    if 0 < b ∧ v + b ≤ s.a.w then
      { s with
        a := { F.host with k := min x.text L, pc := 0, w := b + F.host.w, p := s.panes.length }
        stack := ⟨s.a.next, 0, 0, 0, 0⟩ :: s.stack
        panes := s.panes ++ [⟨b, v, s.a.p, F.host.p⟩] }
    else s.advance s.S (s.pc + 1)
  | none => s.advance s.S (s.pc + 1)

/-- The widths are read from the registers. -/
@[expose] def Port.read (S : Memory) (x : Port) : Port := ⟨S.areg x.queryWidth, S.areg x.answerWidth, x.text, x.pass⟩

/-- The number of qubits of a text that is called. -/
@[expose] def Config.fresh (i : Instruction) (s : Config) : ℕ := if i.f = 0 then 0 else s.S.areg (i.f - 1)

/-- The call of a text. -/
@[expose] def Config.enter (M : ℕ) (i : Instruction) (s : Config) : Config :=
  let v := s.S.areg i.a
  let l := s.S.areg i.b
  let n := s.S.areg i.c
  { a := ⟨i.e, 0, s.fresh i, s.stores.length, s.callers.length, s.panes.length⟩
    top := s.top + s.fresh i
    stack := ⟨s.a.next, v + l, wordBits * n, 1, s.fresh i⟩ :: s.stack
    stores := s.stores ++ [.start [s.S.areg i.d] (readWords s.S.word v (cap M l))]
    callers := s.callers ++ [⟨i.ports.map (Port.read s.S), v + l + n, { s.a with k := 0, pc := 0 }⟩]
    panes := s.panes ++ [{ v := s.top }] }

/-- One transition. `a` is the answer to a call of a name of the main program (its distance from the query and its
words), or holds the bit that is measured as its first word. -/
@[expose] def step (T : Table) (M : ℕ) (a : ℕ × List Word) (s : Config) : Config :=
  match s.ins T with
  | none => s.back M
  | some i =>
    if i.kind = .callName then s.call T.length M a i.a (s.S.areg i.b) else
    if i.kind = .callText then s.enter M i else
    if i.kind = .qcall then s.qcall T.length i.a (s.S.areg i.b) else
      s.advance (i.act M (a.2.headD 0) s.S) (i.next s.S s.pc)

open Classical in
/-- The output of `m` bits; zero if the program has not halted. -/
@[expose] noncomputable def Config.out (T : Table) (m : ℕ) (s : Config) : BitVec m :=
  if s.Fin T then readBits s.S.word (s.S.areg 0) m else 0

/-! ## The operations on qubits -/

/-- A window and a qubit in it: the same qubit in the window from which it is taken. -/
@[expose] def descend (W : List Pane) (y : ℕ × ℕ) : ℕ × ℕ :=
  let x := W.getD y.1 {}
  if x.b = 0 then y else if y.2 < x.b then (x.g, x.v + y.2) else (x.h, y.2 - x.b)

/-- The position in the bank of qubit `j` of window `p`. -/
@[expose] def position (W : List Pane) (p j : ℕ) : ℕ :=
  let y := (descend W)^[W.length] (p, j)
  (W.getD y.1 {}).v + y.2

/-- The position in the bank of each own qubit of the running text. -/
@[expose] def Config.win (s : Config) : ℕ → ℕ := position s.panes s.a.p

/-- What an instruction does to qubits. -/
@[expose] def Instruction.action (i : Instruction) (s : Config) : Option (Action Gate) :=
  let qs := i.registers.map s.S.areg
  if i.kind = .gate ∧ qs.length = i.gate.numQubits ∧ (∀ q ∈ qs, q < s.a.w) ∧ qs.Nodup then
    some (.gate i.gate (qs.map s.win)) else
  if i.kind = .measure ∧ s.S.areg i.b < s.a.w then some (.measure (s.win (s.S.areg i.b))) else
  if i.kind = .callText ∧ s.fresh i ≠ 0 then some (.alloc (s.fresh i)) else none

/-- What the next transition does to qubits, in positions of the bank. -/
@[expose] def Config.action (T : Table) (s : Config) : Option (Action Gate) :=
  match s.ins T with
  | some i => i.action s
  | none => s.stack.head?.bind fun d => if d.qubits ≠ 0 then some (.free d.qubits) else none

theorem action_fin {T : Table} {s : Config} (h : s.Fin T) : s.action T = none := by
  simp [Config.action, h.1, h.2]

theorem length_of_action_gate {T : Table} {s : Config} {g : Gate} {qs : List ℕ} (h : s.action T = some (.gate g qs)) :
    qs.length = g.numQubits := by
  unfold Config.action at h
  split at h
  · simp only [Instruction.action] at h
    split_ifs at h with wellFormed <;> cases h
    simpa using wellFormed.2.1
  · simp [Option.bind_eq_some_iff] at h

end QL.ProgramTable
