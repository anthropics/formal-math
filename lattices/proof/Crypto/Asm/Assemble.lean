/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Syntax
public import Crypto.Util.NatSet
import Crypto.Util.ByRecursor

/-! # The assembler

Data register `d` of the code is machine register `2d` and the literal `w` lives in register `2w + 1`; address
registers 0–4 keep their numbers, `a ≥ 5` is machine register `2a`, and the literal `v` lives in register `2v + 5`.
The literals the code uses (its pool) are loaded by a prologue. -/

namespace Crypto.Asm

open Prog (Store)

variable {Ω Ξ : Type}

/-! ## Registers -/

/-- The machine register of address register `a`; those of the result and the parameters, 0–4, keep their numbers. -/
@[expose] public def areg (a : ℕ) : ℕ := if a < 5 then a else 2 * a

/-- The machine register holding a data operand. -/
@[expose] public def DOp.lower : DOp → ℕ
  | .reg d => 2 * d
  | .lit w => 2 * w.toNat + 1

/-- The machine register holding an address operand. -/
@[expose] public def AOp.lower : AOp → ℕ
  | .reg a => areg a
  | .lit v => 2 * v + 5

/-- The store the code sees in a machine store. -/
@[expose] public def decode (C : Store) : Store := ⟨fun d => C.regs (2 * d), fun a => C.aregs (areg a), C.mem, C.input⟩

/-! ## Literal pools -/

/-- The literals held in registers: words (as naturals) and addresses. -/
@[ext] public structure Pool : Type where
  (data addr : NatSet)

public instance : Union Pool := ⟨fun p q => ⟨p.data ∪ q.data, p.addr ∪ q.addr⟩⟩
public instance : EmptyCollection Pool := ⟨⟨∅, ∅⟩⟩

public instance : Std.Commutative (α := Pool) (· ∪ ·) where
  comm p q := Pool.ext (Std.Commutative.comm (op := (· ∪ ·)) p.data q.data)
    (Std.Commutative.comm (op := (· ∪ ·)) p.addr q.addr)

public instance : Std.Associative (α := Pool) (· ∪ ·) where
  assoc p q r := Pool.ext (Std.Associative.assoc (op := (· ∪ ·)) p.data q.data r.data)
    (Std.Associative.assoc (op := (· ∪ ·)) p.addr q.addr r.addr)

by_recursor
/-- The literal of a data operand. -/
@[expose] public def DOp.pool : DOp → Pool
  | .reg _ => ∅
  | .lit w => ⟨{w.toNat}, ∅⟩

by_recursor
/-- The literal of an address operand. -/
@[expose] public def AOp.pool : AOp → Pool
  | .reg _ => ∅
  | .lit v => ⟨∅, {v}⟩

by_recursor
/-- The literals of a store instruction (a literal move is the machine's own instruction). -/
@[expose] public def Atom.pool : Atom → Pool
  | .mov .. => ∅
  | .op _ _ x y => x.pool ∪ y.pool
  | .aset _ x | .aadd _ x | .asub _ x => x.pool
  | .aget _ b | .acopy _ b | .ld _ b => b.pool
  | .st b x => b.pool ∪ x.pool
  | .ald _ p l => p.pool ∪ l.pool

by_recursor
/-- The literals of a test. -/
@[expose] public def Test.pool : Test → Pool
  | .eq a b => a.pool ∪ b.pool
  | _ => ∅

/-- The literal for the guest's qubits; none if it gets no qubit. -/
@[expose, simp] public def Frame.qubitPool (fr : Frame) : Pool := match fr.qubits with | .lit 0 => ∅ | k => k.pool

by_recursor
/-- The literals of the code, those of its handlers included. -/
@[expose] public def Code.pool : {r : Role} → Code Ω Ξ r → Pool
  | _, .skip | _, .same _ | _, .qsame _ => ∅
  | _, .atom u => u.pool
  | _, .call _ b | _, .qcall _ b | _, .measure _ b => b.pool
  | _, .gate _ bs => Finset.univ.fold (· ∪ ·) ∅ fun j => (bs j).pool
  | _, .host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid _ _ h hq fr b =>
      b.pool ∪ fr.inWords.pool ∪ fr.outWords.pool ∪ fr.qubitPool ∪ fr.param.pool ∪
        (Finset.univ.fold (· ∪ ·) ∅ fun o => (wid o).1.pool ∪ (wid o).2.pool ∪ (h o).pool) ∪
        Finset.univ.fold (· ∪ ·) ∅ fun o => (hq o).pool
  | _, .seq c₁ c₂ => c₁.pool ∪ c₂.pool
  | _, .ite t c₁ c₂ => t.pool ∪ c₁.pool ∪ c₂.pool
  | _, .loop t c t' => t.pool ∪ c.pool ∪ t'.pool
  | _, .code c => c.pool

/-- The words to load: the pool's own, its addresses, and those that build long addresses. -/
@[expose] public def Pool.words (p : Pool) : NatSet :=
  p.addr.toList.foldr (fun v s => if v < maxWord then s else {v % maxWord} ∪ {maxWord} ∪ s) (p.data ∪ p.addr)

/-- The instructions that load a pool: the words, then each address from its words. -/
@[expose] public def Pool.load (p : Pool) : List Prog.Atom :=
  (p.words.toList.map fun v => .const (2 * v + 1) (.ofNat _ v)) ++ p.addr.toList.flatMap fun v =>
    .aset (2 * v + 5) (2 * (v % maxWord) + 1) :: List.replicate (v / maxWord) (.aadd (2 * v + 5) (2 * maxWord + 1))

/-- How many instructions load the pool; each takes one step. -/
@[expose] public def Pool.length (p : Pool) : ℕ :=
  p.words.toList.length + (p.addr.toList.map fun v => 1 + v / maxWord).sum

/-- The prologue sets the registers of the literals: words, then addresses from words. -/
public theorem Pool.forall_load {p : Pool} {Φ : Prog.Atom → Prop} (word : ∀ v ∈ p.words, ∀ w, Φ (.const (2 * v + 1) w))
    (addr : ∀ v ∈ p.addr, ∀ d, Φ (.aset (2 * v + 5) d) ∧ Φ (.aadd (2 * v + 5) d)) : ∀ u ∈ p.load, Φ u := by
  simp only [load, List.forall_mem_append, List.forall_mem_map, List.forall_mem_flatMap, List.forall_mem_cons,
    List.forall_mem_replicate]
  exact ⟨fun v hv => word v hv _, fun v hv => ⟨(addr v hv _).1, .inr (addr v hv _).2⟩⟩

/-! ## Emitting instructions -/

/-- The machine instruction. -/
@[expose] public def Atom.lower : Atom → Prog.Atom
  | .mov d (.lit w) => .const (2 * d) w
  | .mov d (.reg r) => .op .or (2 * d) (2 * r) (2 * r)
  | .op f d x y => .op f (2 * d) x.lower y.lower
  | .aset a x => .aset (areg a) x.lower
  | .aget d b => .aget (2 * d) b.lower
  | .aadd a x => .aadd (areg a) x.lower
  | .asub a x => .asub (areg a) x.lower
  | .acopy a b => .acopy (areg a) b.lower
  | .ald a p l => .ald (areg a) p.lower l.lower
  | .ld d b => .ld (2 * d) b.lower
  | .st b x => .st b.lower x.lower

/-- The jump to `target`, before `rest`. -/
@[expose] public def Test.emit (t : Test) (target : ℕ) (rest : Prog Ω Ξ) : Prog Ω Ξ :=
  match t with
  | .never => rest
  | .always => .cons (.jmp target) rest
  | .zero d => .cons (.jz (2 * d) target) rest
  | .eq a b => .cons (.aje a.lower b.lower target) rest

/-- The frame registers; none for the qubits if their number is the literal 0. -/
@[expose] public def Frame.lower (fr : Frame) : Callee.Frame :=
  ⟨fr.inWords.lower, fr.outWords.lower, match fr.qubits with | .lit 0 => none | k => some k.lower, fr.param.lower⟩

/-- What is emitted: instructions for a position `pc`, before `rest`, or a binding. -/
@[expose, reducible] public def Role.Text (Ω Ξ : Type) : Role → Type 1
  | .stmt => (pc : ℕ) → (rest : Prog Ω Ξ) → Prog Ω Ξ
  | .binding coherent => Binding Ω Ξ (cond coherent Ξ Ω)

by_recursor
/-- The text for the machine. -/
@[expose] public def Code.emit : {r : Role} → Code Ω Ξ r → r.Text Ω Ξ
  | _, .skip => fun _ rest => rest
  | _, .atom u => fun _ => .cons (.atom u.lower)
  | _, .call o b => fun _ => .cons (.call (.name o) b.lower)
  | _, .qcall o b => fun _ => .cons (.qcall o b.lower)
  | _, .gate g bs => fun _ => .cons (.qgate g fun j => (bs j).lower)
  | _, .measure d b => fun _ => .cons (.measure (2 * d) b.lower)
  | _, .host (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq fr b => fun _ =>
      .cons (.call (.text (fun o => ((wid o).1.lower, (wid o).2.lower)) emb A (fun o => (h o).emit)
        (fun o => (hq o).emit) fr.lower) b.lower)
  | _, .seq c₁ c₂ => fun pc rest => c₁.emit pc (c₂.emit (pc + c₁.size) rest)
  | _, .ite t c₁ c₂ => fun pc rest =>
      let pc₁ := pc + t.size + c₂.size + 1
      t.emit pc₁ (c₂.emit (pc + t.size) (.cons (.jmp (pc₁ + c₁.size)) (c₁.emit pc₁ rest)))
  | _, .loop t c t' => fun pc rest =>
      t.emit (pc + t.size + c.size + t'.size) (c.emit (pc + t.size) (t'.emit pc rest))
  | _, .code c => .code (c.emit 0 .nil)
  | _, .same o | _, .qsame o => .same o

/-- The instructions that load the pool `p`, the code, then `rest`. -/
@[expose] public def Code.assembleWith (p : Pool) (c : Code Ω Ξ) (rest : Prog Ω Ξ := .nil) : Prog Ω Ξ :=
  p.load.foldr (fun u => .cons (.atom u)) (c.emit p.length rest)

/-- The program: load the code's literals, run the code. -/
@[expose] public def Code.assemble (c : Code Ω Ξ) : Prog Ω Ξ := c.assembleWith c.pool

/-- What holds of the emitted code and is kept by the loads before it holds of the program. -/
public theorem Code.assembleWith_induction {p : Pool} {c : Code Ω Ξ} {rest : Prog Ω Ξ} {Φ : Prog Ω Ξ → Prop}
    (code : Φ (c.emit p.length rest)) (load : ∀ u ∈ p.load, ∀ P, Φ P → Φ (.cons (.atom u) P)) :
    Φ (c.assembleWith p rest) :=
  List.foldrRecOn p.load _ code fun P h u hu => load u hu P h

/-! ## Lengths -/

public theorem Test.length_emit (t : Test) (n : ℕ) (rest : Prog Ω Ξ) :
    (t.emit n rest).length = t.size + rest.length := by
  cases t <;> simp [emit, Prog.length]

public theorem Code.length_emit (c : Code Ω Ξ) (pc : ℕ) (rest : Prog Ω Ξ) :
    (c.emit pc rest).length = c.length + rest.length := by
  have bound {q} (b : Code Ω Ξ (.binding q)) (ih : ∀ c, b = .code c → (c.emit 0 .nil).length = c.length + 0) :
      Prog.bindingLength b.emit = b.length := by
    cases b <;> simp [emit, length, ih]
  induction c using stmt_induction generalizing pc rest
  case host ih ih' =>
    simp only [emit, length, Prog.length, fun o => bound _ (ih o · · 0 .nil), fun o => bound _ (ih' o · · 0 .nil)]
  all_goals simp [emit, length, Prog.length, Test.length_emit, *] <;> omega

public theorem Pool.length_load (p : Pool) : p.load.length = p.length := by
  simp [load, length, List.length_flatMap, Nat.add_comm]

@[simp] public theorem Code.length_assembleWith (p : Pool) (c : Code Ω Ξ) :
    (c.assembleWith p).length = p.length + c.length := by
  suffices ∀ (l : List Prog.Atom) (P : Prog Ω Ξ), (l.foldr (fun u => .cons (.atom u)) P).length = l.length + P.length by
    rw [assembleWith, this, p.length_load, length_emit, Prog.length, Nat.add_zero]
  intro l P
  induction l <;> simp [Prog.length, *]; omega

@[simp] public theorem Code.length_assemble (c : Code Ω Ξ) : c.assemble.length = c.pool.length + c.length :=
  c.length_assembleWith _

/-- The time not spent in the code: the length of the program and the steps of the prologue. -/
@[expose] public def Code.overhead (c : Code Ω Ξ) : ℕ := c.length + 2 * c.pool.length

public theorem Code.overhead_eq (c : Code Ω Ξ) : c.overhead = c.assemble.length + c.pool.length := by
  rw [overhead, length_assemble]; omega

/-! ## Classical code assembles to a classical program -/

public theorem Code.Classical.emit {c : Code Ω Ξ} (h : c.Classical) (pc : ℕ) {rest : Prog Ω Ξ} (hr : rest.Classical) :
    (c.emit pc rest).Classical := by
  have test (t : Test) (n : ℕ) {P : Prog Ω Ξ} (h : P.Classical) : (t.emit n P).Classical := by cases t <;> exact h
  induction c using stmt_induction generalizing pc rest
  case skip | atom | call => exact hr
  case qcall | gate | measure => exact (h trivial).elim
  case host bound _ _ _ ih _ =>
    refine Prog.classical_text.2 ⟨by simp [Frame.lower, (h.1 trivial).1], (h.1 trivial).2, fun o => ?_, hr⟩
    cases e : bound o
    exacts [Prog.classical_code.2 (ih o _ e (e ▸ h.2.1 o :) 0 rfl), Prog.classical_same]
  case seq ih₁ ih₂ => exact ih₁ h.1 _ (ih₂ h.2 _ hr)
  case ite ih₁ ih₂ => exact test _ _ (ih₂ h.2 _ (ih₁ h.1 _ hr :))
  case loop ih => exact test _ _ (ih h _ (test _ _ hr))

public theorem Code.Classical.assembleWith {c : Code Ω Ξ} (h : c.Classical) (p : Pool) {rest : Prog Ω Ξ}
    (hr : rest.Classical) : (c.assembleWith p rest).Classical :=
  assembleWith_induction (h.emit _ hr) fun _ _ _ => id

public theorem Code.Classical.assemble {c : Code Ω Ξ} (h : c.Classical) : c.assemble.Classical :=
  h.assembleWith _ rfl

/-! ## What the code does not hand on, the program does not hand on -/

section
variable {c : Code Ω Ξ} {n : Ω → Prop} (h : c.Avoids False n)
include h

public theorem Code.Avoids.emit (pc : ℕ) {rest : Prog Ω Ξ} (hr : rest.Withholds n) : (c.emit pc rest).Withholds n := by
  have test (t : Test) (k : ℕ) {P : Prog Ω Ξ} (h : P.Withholds n) : (t.emit k P).Withholds n := by cases t <;> exact h
  induction c using stmt_induction generalizing pc rest
  case host bound qbound _ _ ih ih' =>
    refine ⟨fun o => ?_, fun o => ?_, hr⟩ <;> dsimp only
    · cases e : bound o
      exacts [ih o _ e (e ▸ h.2.1 o :) 0 (rest := .nil) trivial, (e ▸ h.2.1 o :)]
    · cases e : qbound o
      exacts [ih' o _ e (e ▸ h.2.2 o :) 0 (rest := .nil) trivial, id]
  case seq ih₁ ih₂ => exact ih₁ h.1 _ (ih₂ h.2 _ hr)
  case ite ih₁ ih₂ => exact test _ _ (ih₂ h.2 _ (ih₁ h.1 _ hr :))
  case loop ih => exact test _ _ (ih h _ (test _ _ hr))
  all_goals exact hr

public theorem Code.Avoids.assembleWith (p : Pool) {rest : Prog Ω Ξ} (hr : rest.Withholds n) :
    (c.assembleWith p rest).Withholds n :=
  assembleWith_induction (h.emit _ hr) fun _ _ _ => id

end

end Crypto.Asm
