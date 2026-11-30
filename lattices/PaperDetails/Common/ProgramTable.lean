/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import CryptoDefs.Foundations

/-! The description of a program of the machine: a table of lists of instructions, one list for each
subprogram that the program calls, directly or not. Oracles are named by numbers. -/

@[expose] public section

namespace QL

open Crypto Prog

namespace ProgramTable

/-- The kinds of instructions. -/
inductive Kind : Type
  | const | op | aset | aget | aadd | asub | acopy | ald | ld | st | aje | callName | callText | jmp | jz
  | gate | measure | qcall
  deriving @[expose] DecidableEq

/-- How an oracle of a subprogram is answered: the registers that hold the widths of query and answer, and the number of
the list that answers (`text`); `pass` is 0, or one more than the number of the caller's oracle that answers instead. -/
structure Port : Type where
  (queryWidth answerWidth text pass : ℕ := 0)

/-- An instruction: its kind and its arguments; a call of a subprogram has a port for each of its oracles, a gate has
the registers that name its qubits. -/
structure Instruction : Type where
  kind : Kind
  (a b c d e f : ℕ := 0)
  word : Word := 0
  op : Op := .add
  ports : List Port := []
  gate : Gate := .x
  registers : List ℕ := []

/-- The lists of instructions. -/
abbrev Table : Type := List (List Instruction)

/-- The description of an instruction on registers and memory. -/
def atomInstruction : Atom → Instruction
  | .const d w => { kind := .const, a := d, word := w }
  | .op f d a b => { kind := .op, op := f, a := d, b := a, c := b }
  | .aset a d => { kind := .aset, a, b := d }
  | .aget d a => { kind := .aget, a := d, b := a }
  | .aadd a d => { kind := .aadd, a, b := d }
  | .asub a d => { kind := .asub, a, b := d }
  | .acopy a b => { kind := .acopy, a, b }
  | .ald a p l => { kind := .ald, a, b := p, c := l }
  | .ld d a => { kind := .ld, a := d, b := a }
  | .st a d => { kind := .st, a, b := d }

/-- The description of an instruction. Oracles are numbered by `num`; a called subprogram is the list number `k` and has
the ports `hs`; `f` is 0 if it gets no qubits, else one more than the register that holds their number. -/
def instructionOf {Ω Ξ : Type} (num : Ω ⊕ Ξ → Option ℕ) (k : ℕ) (hs : List Port) : Instr Ω Ξ → Instruction
  | .atom u => atomInstruction u
  | .aje a b t => { kind := .aje, a, b, c := t }
  | .call (.name o) r => { kind := .callName, a := (num (.inl o)).getD 0, b := r }
  | .call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ _ _ _ fr) r =>
    { kind := .callText, a := r, b := fr.ℓ, c := fr.n, d := fr.lv, e := k, f := fr.k.elim 0 (· + 1), ports := hs }
  | .qgate gate rs => { kind := .gate, gate, registers := .ofFn rs }
  | .measure d r => { kind := .measure, a := d, b := r }
  | .qcall o r => { kind := .qcall, a := (num (.inr o)).getD 0, b := r }
  | .jmp t => { kind := .jmp, a := t }
  | .jz c t => { kind := .jz, a := c, b := t }

/-- The port of the oracle `o`, with the widths `wid`, the answering list `j` and the entry `p` for `pass`. -/
def Port.of {Ω Ξ : Type} (wid : Ω → ℕ × ℕ) (emb : Ξ → Ω) (o : Ω ⊕ Ξ) (j : ℕ) (p : ℕ := 0) : Port :=
  ⟨(wid (o.elim id emb)).1, (wid (o.elim id emb)).2, j, p⟩

mutual
/-- `l` describes the program; its subprograms stand in `T`, and the oracles that it calls have numbers. -/
def Describes (T : Table) {Ω Ξ : Type} (num : Ω ⊕ Ξ → Option ℕ) : Prog Ω Ξ → List Instruction → Prop
  | .nil, l => l = []
  | .cons i P, l => ∃ k hs l', l = instructionOf num k hs i :: l' ∧ DescribesInstruction T num k hs i ∧
    Describes T num P l'
/-- The subprograms that an instruction calls stand in `T`; the oracles that it calls or hands on have numbers. -/
def DescribesInstruction (T : Table) {Ω Ξ : Type} (num : Ω ⊕ Ξ → Option ℕ) (k : ℕ) (hs : List Port) : Instr Ω Ξ → Prop
  | .call (.name o) _ => ∃ n, num (.inl o) = some n
  | .qcall o _ => ∃ n, num (.inr o) = some n
  | .call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq _) _ =>
    ∃ num', (∃ l, T[k]? = some l ∧ Describes T num' A l) ∧ ∀ o n, num' o = some n →
      ∃ j p, hs[n]? = some (.of wid emb o j p) ∧
        o.elim (fun o => DescribesBinding T num .inl j p (h o)) fun o => DescribesBinding T num .inr j p (hq o)
  | _ => True
/-- The list `j` answers and `p = 0`, or `p` is one more than the number of the oracle that is handed on. -/
def DescribesBinding (T : Table) {Ω Ξ N : Type} (num : Ω ⊕ Ξ → Option ℕ) (tag : N → Ω ⊕ Ξ) (j p : ℕ) :
    Binding Ω Ξ N → Prop
  | .code P => p = 0 ∧ ∃ l, T[j]? = some l ∧ Describes T num P l
  | .same o => ∃ m, num (tag o) = some m ∧ p = m + 1
end

/-- The numbers of the oracles of a main program. -/
def numbers {Ω : Type} (num : Ω → ℕ) : Ω ⊕ Empty → Option ℕ := Sum.elim (fun o => some (num o)) Empty.elim

end ProgramTable

end QL
