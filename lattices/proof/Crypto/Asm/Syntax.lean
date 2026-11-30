/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.CallCost
import Crypto.Util.ByRecursor

/-! # Structured assembly

The machine's instructions with literal operands and structured control flow. Registers are numbered from 0 in each
file; address register 0 points at the result and 1–4 hold up to four parameters. `Code.assemble` gives each literal
a register of its own, so an instruction with literal operands is still one step. -/

namespace Crypto.Asm

open Prog (Store awt)

/-- The largest word, as a natural: long addresses are built in steps of it. -/
public abbrev maxWord : ℕ := 2 ^ 64 - 1

/-- `x` is at most `T` or fits a word: handling it costs no more than handling `T`. -/
@[expose] public def Cheap (T x : ℕ) : Prop := x ≤ T ∨ x < 2 ^ wordBits

section
variable {T x y : ℕ}

public theorem awt_le_of_cheap (h : Cheap T x) : awt x ≤ awt T :=
  h.elim Prog.awt_mono fun h => Prog.awt_eq_zero h ▸ Nat.zero_le _

public theorem Cheap.of_le (h : Cheap T x) (hy : y ≤ x) : Cheap T y := h.imp hy.trans hy.trans_lt

public theorem Cheap.min {N : ℕ} (h : Cheap T x) (hN : x ≤ N) : Cheap (min T N) x := h.imp_left (le_min · hN)

public theorem Cheap.div_le (h : Cheap T x) : x / 2 ^ 64 ≤ T / 2 ^ 64 := by simp only [Cheap, wordBits] at h; omega

end

/-- A source operand: a register or a literal. -/
public inductive Operand (α : Type) : Type where
  | reg (r : ℕ)
  | lit (v : α)

/-- Its value in the register file `f`. -/
@[expose] public def Operand.eval {α : Type} (f : ℕ → α) : Operand α → α
  | .reg r => f r
  | .lit v => v

@[simp] public theorem Operand.eval_reg {α : Type} (f : ℕ → α) (r : ℕ) : (reg r).eval f = f r := rfl
@[simp] public theorem Operand.eval_lit {α : Type} (f : ℕ → α) (v : α) : (lit v).eval f = v := rfl

public theorem eval_update {α : Type} {a : ℕ} {b : Operand α} (h : b ≠ .reg a) (f : ℕ → α) (v : α) :
    b.eval (Function.update f a v) = b.eval f := by
  cases b with
  | lit => rfl
  | reg r => exact Function.update_of_ne (fun e => h (congrArg _ e)) ..

/-- A data operand. -/
public abbrev DOp : Type := Operand Word

/-- An address operand; the literal may have any size. -/
public abbrev AOp : Type := Operand ℕ

/-- Store instructions (`d`: a data register, `a`: an address register). -/
public inductive Atom : Type where
  /-- `d := x` -/
  | mov (d : ℕ) (x : DOp)
  /-- `d := f x y` -/
  | op (f : Op) (d : ℕ) (x y : DOp)
  /-- `a := x` -/
  | aset (a : ℕ) (x : DOp)
  /-- `d := b mod 2^64` -/
  | aget (d : ℕ) (b : AOp)
  /-- `a := a + x` -/
  | aadd (a : ℕ) (x : DOp)
  /-- `a := a - x`, stopping at 0 -/
  | asub (a : ℕ) (x : DOp)
  /-- `a := b` -/
  | acopy (a : ℕ) (b : AOp)
  /-- `a :=` the number spelled by the `l` words at `p` -/
  | ald (a : ℕ) (p l : AOp)
  /-- `d := mem[b]` -/
  | ld (d : ℕ) (b : AOp)
  /-- `mem[b] := x` -/
  | st (b : AOp) (x : DOp)

by_recursor
/-- A store instruction's effect. -/
@[expose, simp] public def Atom.act : Atom → Store → Store
  | .mov d x, C => C.setReg d (x.eval C.regs)
  | .op f d x y, C => C.setReg d (f.eval (x.eval C.regs) (y.eval C.regs))
  | .aset a x, C => C.setAddr a (x.eval C.regs).toNat
  | .aget d b, C => C.setReg d (BitVec.ofNat wordBits (b.eval C.aregs))
  | .aadd a x, C => C.setAddr a (C.aregs a + (x.eval C.regs).toNat)
  | .asub a x, C => C.setAddr a (C.aregs a - (x.eval C.regs).toNat)
  | .acopy a b, C => C.setAddr a (b.eval C.aregs)
  | .ald a p l, C => C.setAddr a (wordsNum (readWords C.mem (p.eval C.aregs) (l.eval C.aregs)))
  | .ld d b, C => C.setReg d (C.mem (b.eval C.aregs))
  | .st b x, C => C.write (b.eval C.aregs) [x.eval C.regs]

by_recursor
/-- Its steps: one, and the further words that it moves into an address register. -/
@[expose, simp] public def Atom.steps : Atom → Store → ℕ
  | .mov .., _ | .op .., _ | .aset .., _ | .aget .., _ | .aadd .., _ | .asub .., _ | .ld .., _ | .st .., _ => 1
  | .acopy _ b, C => 1 + awt (b.eval C.aregs)
  | .ald _ _ l, C => 1 + l.eval C.aregs

/-- The condition of a jump. -/
public inductive Test : Type where
  /-- no jump instruction at all -/
  | never
  | always
  /-- data register `d` is zero -/
  | zero (d : ℕ)
  /-- two addresses are equal -/
  | eq (a b : AOp)

by_recursor
/-- Whether the jump is taken. -/
@[expose, simp] public def Test.Holds : Test → Store → Prop
  | .never, _ => False
  | .always, _ => True
  | .zero d, C => C.regs d = 0
  | .eq a b, C => a.eval C.aregs = b.eval C.aregs

by_recursor
/-- How many instructions, and steps, the jump takes. -/
@[expose, simp] public def Test.size : Test → ℕ
  | .never => 0
  | .always | .zero _ | .eq .. => 1

/-- What a hosted program is started with: input and result length, qubits, its parameter. -/
public structure Frame : Type where
  (inWords outWords qubits param : AOp)

/-- What a piece of text is: a statement, or the binding of a name of a hosted program. -/
public inductive Role : Type where
  | stmt
  | binding (coherent : Bool)

/-- Structured code over classical oracle names `Ω` and coherent names `Ξ`, and the bindings of the names of its
guests. A recursion over it generalizes the role. -/
public inductive Code (Ω Ξ : Type) : (role : Role := .stmt) → Type 1 where
  | skip : Code Ω Ξ
  | atom (u : Atom) : Code Ω Ξ
  /-- ask `o` the query at address `b`; the answer is written right after it -/
  | call (o : Ω) (b : AOp) : Code Ω Ξ
  /-- ask `o` in superposition on qubits `b, b + 1, …` -/
  | qcall (o : Ξ) (b : AOp) : Code Ω Ξ
  | gate (g : Gate) (bs : Fin g.numQubits → AOp) : Code Ω Ξ
  /-- measure qubit `b` into data register `d` -/
  | measure (d : ℕ) (b : AOp) : Code Ω Ξ
  /-- run `A` on the input at `b`, result and queries after it, its names being bound by `h` and `hq` -/
  | host {Ω' Ξ' : Type} [fΩ : Fintype Ω'] [fΞ : Fintype Ξ'] [dΩ : DecidableEq Ω'] [dΞ : DecidableEq Ξ']
      (wid : Ω' → AOp × AOp) (emb : Ξ' → Ω') (A : Prog Ω' Ξ') (h : Ω' → Code Ω Ξ (.binding false))
      (hq : Ξ' → Code Ω Ξ (.binding true)) (fr : Frame) (b : AOp) : Code Ω Ξ
  /-- `c₁`, then `c₂` -/
  | seq (c₁ c₂ : Code Ω Ξ) : Code Ω Ξ
  /-- `c₁` if `t` holds, else `c₂` (and one jump over `c₁`) -/
  | ite (t : Test) (c₁ c₂ : Code Ω Ξ) : Code Ω Ξ
  /-- leave if `exit` holds; run `body`; start over if `again` holds -/
  | loop (exit : Test) (body : Code Ω Ξ) (again : Test) : Code Ω Ξ
  /-- the name is answered by `c`, on the store of the host -/
  | protected code {coherent : Bool} (c : Code Ω Ξ) : Code Ω Ξ (.binding coherent)
  /-- the name `o` of the host is handed on -/
  | protected same (o : Ω) : Code Ω Ξ (.binding false)
  | protected qsame (o : Ξ) : Code Ω Ξ (.binding true)

namespace Code

variable {Ω Ξ Ω' Ξ' : Type} {r : Role}

/-- Induction on statements. -/
@[elab_as_elim] public theorem stmt_induction {motive : Code Ω Ξ → Prop} (skip : motive skip)
    (atom : ∀ u, motive (atom u)) (call : ∀ o b, motive (call o b)) (qcall : ∀ o b, motive (qcall o b))
    (gate : ∀ g bs, motive (gate g bs)) (measure : ∀ d b, motive (measure d b))
    (host : ∀ {Ω' Ξ'} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] wid (emb : Ξ' → Ω') A h hq fr b,
      (∀ o c, h o = .code c → motive c) → (∀ o c, hq o = .code c → motive c) → motive (host wid emb A h hq fr b))
    (seq : ∀ c₁ c₂, motive c₁ → motive c₂ → motive (seq c₁ c₂))
    (ite : ∀ t c₁ c₂, motive c₁ → motive c₂ → motive (ite t c₁ c₂)) (loop : ∀ t c t', motive c → motive (loop t c t'))
    (c : Code Ω Ξ) : motive c :=
  c.rec (motive := fun | .stmt, c => motive c | .binding _, b => ∀ c, b = .code c → motive c) skip atom call qcall gate
    measure host seq ite loop (fun _ h _ e => by cases e; exact h) (fun _ => nofun) fun _ => nofun

@[inherit_doc] scoped infixr:30 " ;; " => Code.seq

/-- Repeat `c` until `t` holds, testing first. -/
public abbrev whileNot (t : Test) (c : Code Ω Ξ) : Code Ω Ξ := loop t c .always

/-- Run `c`, and again while `t` holds. -/
public abbrev doWhile (c : Code Ω Ξ) (t : Test) : Code Ω Ξ := loop .never c t

/-- Run `c` unless `t` holds. -/
public abbrev ifNot (t : Test) (c : Code Ω Ξ) : Code Ω Ξ := loop t c .never

by_recursor
/-- How many program positions the code takes. -/
@[expose] public def size : {r : Role} → Code Ω Ξ r → ℕ
  | _, skip => 0
  | _, seq c₁ c₂ => c₁.size + c₂.size
  | _, ite t c₁ c₂ => t.size + c₂.size + 1 + c₁.size
  | _, loop t c t' => t.size + c.size + t'.size
  | _, _ => 1

by_recursor
/-- The length of its text, hosted programs and handlers included; a name handed on takes one position. -/
@[expose] public def length : {r : Role} → Code Ω Ξ r → ℕ
  | _, skip => 0
  | _, host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ A h hq _ _ =>
      1 + A.length + (∑ o, (h o).length) + ∑ o, (hq o).length
  | _, seq c₁ c₂ => c₁.length + c₂.length
  | _, ite t c₁ c₂ => t.size + c₂.length + 1 + c₁.length
  | _, loop t c t' => t.size + c.length + t'.size
  | _, .code c => c.length
  | _, _ => 1

by_recursor
/-- If `quantum`, there is no quantum instruction, in hosted programs and handlers of classical names either. None of
the classical names in `handed` is handed on to a hosted program, none in `called` is called. -/
@[expose, simp] public def Avoids :
    {r : Role} → Code Ω Ξ r → (quantum : Prop) → (handed : Ω → Prop) → (called : Ω → Prop := ⊥) → Prop
  | _, skip, _, _, _ | _, atom _, _, _, _ | _, .qsame _, _, _, _ => True
  | _, call o _, _, _, b => ¬b o
  | _, .same o, _, n, _ => ¬n o
  | _, qcall .., q, _, _ | _, gate .., q, _, _ | _, measure .., q, _, _ => ¬q
  | _, host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ A h hq fr _, q, n, b =>
      (q → fr.qubits = .lit 0 ∧ A.Classical) ∧ (∀ o, (h o).Avoids q n b) ∧ ∀ o, (hq o).Avoids False n b
  | _, seq c₁ c₂, q, n, b | _, ite _ c₁ c₂, q, n, b => c₁.Avoids q n b ∧ c₂.Avoids q n b
  | _, loop _ c _, q, n, b | _, .code c, q, n, b => c.Avoids q n b

/-- No quantum instruction. -/
public abbrev Classical (c : Code Ω Ξ r) : Prop := c.Avoids True ⊥

/-- No classical name is handed on. -/
public abbrev HandsNone (c : Code Ω Ξ r) : Prop := c.Avoids False ⊤

public theorem Avoids.mono {c : Code Ω Ξ r} {q q' : Prop} {n n' b b' : Ω → Prop} (h : c.Avoids q n b) (hq : q' → q)
    (hn : n' ≤ n) (hb : b' ≤ b := by rfl) : c.Avoids q' n' b' := by
  induction c generalizing q q' with
  | call o => exact mt (hb o) h
  | same o => exact mt (hn o) h
  | qcall | gate | measure => exact mt hq h
  | host _ _ _ _ _ _ _ ih ih' => exact ⟨h.1 ∘ hq, fun o => ih o (h.2.1 o) hq, fun o => ih' o (h.2.2 o) id⟩
  | seq _ _ ih ih' | ite _ _ _ ih ih' => exact ⟨ih h.1 hq, ih' h.2 hq⟩
  | loop _ _ _ ih | code _ ih => exact ih h hq
  | _ => trivial

@[simp] public theorem avoids_bot (c : Code Ω Ξ r) : c.Avoids False ⊥ := by induction c <;> simp [*]

public theorem Classical.host [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ'] {wid} {emb : Ξ' → Ω'} {A h hq}
    {fr : Frame} {a} (plain : fr.qubits = .lit 0) (guest : A.Classical) (handlers : ∀ o, (h o).Classical) :
    (host wid emb A h hq fr a : Code Ω Ξ).Classical :=
  ⟨fun _ => ⟨plain, guest⟩, handlers, fun _ => avoids_bot _⟩

/-- Run `c` on `k` new qubits followed by those in use; address register 0 is cleared. -/
@[expose] public def alloc (k : AOp) (c : Code Ω Ξ) : Code Ω Ξ :=
  host (Ω' := Unit) (Ξ' := Unit) (fun _ => (k, .lit 0)) id (.cons (.qcall () 0) .nil) (fun _ => .code skip)
    (fun _ => .code (seq c (atom (.aset 0 (.lit 0))))) ⟨.lit 0, .lit 0, k, .lit 0⟩ (.lit 0)

/-- The steps of `alloc` around the code. -/
@[expose] public def allocCost (k : ℕ) : ℕ := 11 + k + awt k + words k

/-- The space of its frame. -/
@[expose] public def allocSpace (k : ℕ) : ℕ := k + 6 + Prog.wt k

end Code

end Crypto.Asm
