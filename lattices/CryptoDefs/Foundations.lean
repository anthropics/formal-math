/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Batteries.Data.BitVec.Basic
public import CryptoDefs.Blocks
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.FinEnum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Set.Card

/-! The machine: a classical register machine that controls a bank of qubits (Knill's QRAM); `classical` singles out
the programs that use no qubit. Data registers hold 64-bit words, address registers hold naturals. A program is a flat
list of instructions without a data stack; frames nest by `call` and `qcall` only, and all count on one clock. There
are six gates and no quantum-addressed memory. A measurement keeps both branches. `exec` iterates `step` on fuel. -/

namespace Crypto

open scoped Matrix

/-- The word width: the machine's one fixed size. -/
public abbrev wordBits : ℕ := 64

/-- The machine word. -/
public abbrev Word : Type := BitVec wordBits

/-! ## Words -/

/-- The number the words spell, least significant first. -/
@[expose] public def wordsNum : List Word → ℕ
  | [] => 0
  | w :: ws => w.toNat + 2 ^ wordBits * wordsNum ws

/-! `wordsBits` / `toWords` cut a string of any length into 64-bit words, the last one ragged; an exact product
`k * t` of bits is the block codec `blocks` / `pack` (Blocks.lean). -/

/-- The words as one `n`-bit word (first word lowest), cut or zero-extended. -/
@[expose] public def wordsBits (ws : List Word) (n : ℕ) : BitVec n := BitVec.ofNat n (wordsNum ws)

/-- How many words hold `n` bits. -/
@[expose] public def words (n : ℕ) : ℕ := (n + wordBits - 1) / wordBits

/-- An `n`-bit word as `words n` words, low first, the last one ragged. -/
@[expose] public def toWords {n : ℕ} (x : BitVec n) : List Word :=
  (List.range (words n)).map fun i => x.extractLsb' (wordBits * i) wordBits

/-- `f` with `ws` written at `d, d+1, …` (words into a store, numbers into address registers). -/
@[expose] public def writeAt {α : Type} (f : ℕ → α) (d : ℕ) (ws : List α) : ℕ → α :=
  fun i => if d ≤ i then (ws[i - d]?).getD (f i) else f i

/-- The `n` words of `f` at `v, v+1, …`. -/
@[expose] public def readWords (f : ℕ → Word) (v n : ℕ) : List Word := (List.range n).map fun i => f (v + i)

/-- The `n` bits of `f` from word `v` on. -/
@[expose] public def readBits (f : ℕ → Word) (v n : ℕ) : BitVec n := wordsBits (readWords f v (words n)) n

/-! ## The arithmetic-logic unit: word operations, one step each (multiply and divide too); none for vectors,
carry-less products, ciphers or floating point, so code relying on them is overstated -/

/-- The word operations (`popcnt`, `clz` ignore their second operand). -/
public inductive Op : Type where
  | add | sub | mul | mulh | udiv | urem | and | or | xor | shl | shr | sra | rotl | popcnt | clz | eq | ult
deriving DecidableEq, Repr

/-- Their meaning (`mulh`: the product's high word; comparisons 1/0; `x / 0 = 0`, `x % 0 = x`). -/
@[expose] public def Op.eval : Op → Word → Word → Word
  | .add, x, y => x + y
  | .sub, x, y => x - y
  | .mul, x, y => x * y
  | .mulh, x, y => BitVec.ofNat wordBits (x.toNat * y.toNat / 2 ^ wordBits)
  | .udiv, x, y => x / y
  | .urem, x, y => x % y
  | .and, x, y => x &&& y
  | .or, x, y => x ||| y
  | .xor, x, y => x ^^^ y
  | .shl, x, y => x <<< y.toNat
  | .shr, x, y => x >>> y.toNat
  | .sra, x, y => x.sshiftRight y.toNat
  | .rotl, x, y => x.rotateLeft y.toNat
  | .popcnt, x, _ => BitVec.ofNat wordBits ((List.range wordBits).countP fun i => x.getLsbD i)
  | .clz, x, _ => BitVec.ofNat wordBits (wordBits - x.toNat.size)
  | .eq, x, y => if x = y then 1 else 0
  | .ult, x, y => if x.toNat < y.toNat then 1 else 0

/-! ## Qubits: a bank of `W` qubits is a (subnormalized) density operator indexed by `BitVec W`; a fixed gate set -/

/-- Operators on `n` qubits; `Fintype (BitVec n)` comes from Mathlib's `FinEnum` instance. -/
public abbrev QState (n : ℕ) : Type := Matrix (BitVec n) (BitVec n) ℂ

/-- A bank: how many qubits, and their state. -/
public structure QBank : Type where
  W : ℕ
  qs : QState W

/-- The bits of `x` at positions `q 0, …, q (k-1)`. -/
@[expose] public def pick {n k : ℕ} (q : Fin k → Fin n) (x : BitVec n) : BitVec k := .ofFnLE fun j => x[q j]

/-- `x` and `y` agree off the image of `q`. -/
public abbrev AgreeOff {n k : ℕ} (q : Fin k → Fin n) (x y : BitVec n) : Prop := ∀ i, (∀ j, q j ≠ i) → x[i] = y[i]

/-- Conjugation: the state `σ` after the unitary `V`. -/
@[expose] public noncomputable def QState.conj {n : ℕ} (V σ : QState n) : QState n := V * σ * Vᴴ

/-- The `k`-qubit operator `U` on qubits `q` of `n`. -/
@[expose] public noncomputable def onQubits {n k : ℕ} (U : Matrix (BitVec k) (BitVec k) ℂ) (q : Fin k → Fin n) :
    QState n :=
  Matrix.of fun x y => if AgreeOff q x y then U (pick q x) (pick q y) else 0

/-- `r` written onto qubits `q` of an all-zero word. -/
@[expose] public def spread {n b : ℕ} (q : Fin b → Fin n) (r : BitVec b) : BitVec n :=
  .ofFnLE fun p => decide (∃ j, q j = p ∧ r[j] = true)

/-- A classical map `π` on basis words as an operator: the 0/1 matrix taking `|v⟩` to `|π v⟩`. -/
@[expose] public def classicalU {n : ℕ} (π : BitVec n → BitVec n) : Matrix (BitVec n) (BitVec n) ℂ :=
  Matrix.of fun u v => if u = π v then 1 else 0

/-- `|x⟩|y⟩ ↦ |x⟩|y ⊕ f x⟩`, `x` on `qx`, `y` on `qy` (injective, disjoint): conjugation by it. -/
@[expose] public noncomputable def QState.oracleAt {n a b : ℕ} (qx : Fin a → Fin n) (qy : Fin b → Fin n)
    (f : BitVec a → BitVec b) (σ : QState n) : QState n :=
  QState.conj (classicalU fun v => v ^^^ spread qy (f (pick qx v))) σ

/-- The basis state `|x⟩⟨x|`. -/
@[expose] public def QState.basis {n : ℕ} (x : BitVec n) : QState n :=
  Matrix.of fun y y' => if y = x ∧ y' = x then 1 else 0

/-- The state after reading `m` on qubit `q`, unnormalized: its trace is that probability. -/
@[expose] public def QState.measured {n : ℕ} (q : Fin n) (m : Bool) (σ : QState n) : QState n :=
  Matrix.of fun x y => if x[q] = m ∧ y[q] = m then σ x y else 0

/-- `k` fresh qubits `|0…0⟩` appended on top. -/
@[expose] public def QState.extend {W : ℕ} (σ : QState W) (k : ℕ) : QState (W + k) :=
  Matrix.of fun x y =>
    if x.extractLsb' W k = 0 ∧ y.extractLsb' W k = 0 then σ (x.extractLsb' 0 W) (y.extractLsb' 0 W) else 0

/-- The bank with `k` fresh qubits `|0…0⟩` on top (the bank a guest text starts with). -/
@[expose] public def QBank.extend (K : QBank) (k : ℕ) : QBank := ⟨K.W + k, K.qs.extend k⟩

/-- The bottom `W` qubits, the rest traced out. -/
@[expose] public noncomputable def QState.traceTo (W : ℕ) {V : ℕ} (σ : QState V) : QState W :=
  if h : W ≤ V then
    Matrix.of fun x y => ∑ z : BitVec (V - W), σ ((z ++ x).cast (by omega)) ((z ++ y).cast (by omega))
  else 0

/-- Own qubits `ix 0…ix (k-1)` (each `< w`) as distinct bank positions under window `win`, if so. -/
@[expose] public def qubits (win : ℕ → ℕ) (w W k : ℕ) (ix : Fin k → ℕ) :
    Option {q : Fin k → Fin W // Function.Injective q} :=
  if h : ∀ j : Fin k, ix j < w ∧ win (ix j) < W then
    let q : Fin k → Fin W := fun j => ⟨win (ix j), (h j).2⟩
    if hq : Function.Injective q then some ⟨q, hq⟩ else none
  else none

/-- `|x⟩|y⟩ ↦ |x⟩|y ⊕ f x⟩`, `x` then `y` at `blk 0, …` (no-op unless distinct bank qubits) -/
@[expose] public noncomputable def QBank.oracle {a b : ℕ} (f : BitVec a → BitVec b) (blk : ℕ → ℕ) (K : QBank) : QBank :=
  match qubits blk (a + b) K.W (a + b) (fun j => j) with
  | some q => ⟨K.W, K.qs.oracleAt (fun j => q.1 (j.castAdd b)) (fun j => q.1 (j.natAdd a)) f⟩
  | none => K

/-- The gates: Pauli X, Hadamard, S, T, controlled-NOT (control first), Toffoli (controls first). -/
public inductive Gate : Type where
  | x | h | s | t | cnot | ccx
deriving DecidableEq, Repr

/-- How many qubits each acts on. -/
public abbrev Gate.numQubits : Gate → ℕ
  | .x | .h | .s | .t => 1
  | .cnot => 2
  | .ccx => 3

/-- Their matrices (bit `j` of the index is the gate's qubit `j`). -/
@[expose] public noncomputable def Gate.mat : (g : Gate) → Matrix (BitVec g.numQubits) (BitVec g.numQubits) ℂ
  | .x => classicalU fun v : BitVec 1 => v ^^^ 1#1
  | .h => Matrix.of fun u v : BitVec 1 => if u = 1#1 ∧ v = 1#1 then -((Real.sqrt 2)⁻¹ : ℂ) else ((Real.sqrt 2)⁻¹ : ℂ)
  | .s => Matrix.of fun u v : BitVec 1 => if u ≠ v then 0 else if u = 1#1 then Complex.I else 1
  | .t => Matrix.of fun u v : BitVec 1 => if u ≠ v then 0 else if u = 1#1 then ⟨Real.sqrt 2 / 2, Real.sqrt 2 / 2⟩ else 1
  | .cnot => classicalU fun v : BitVec 2 => if v[0] then v ^^^ 2#2 else v
  | .ccx => classicalU fun v : BitVec 3 => if v[0] ∧ v[1] then v ^^^ 4#3 else v

/-! ## Oracles: names with widths and price, coherent names a sub-alphabet; answers may read the transcript -/

/-- Oracle names' widths (bits), prices (steps), coherent sub-alphabet `emb`, coherent prices. -/
public structure Arity (Ω Ξ : Type) : Type where
  inLen : Ω → ℕ
  outLen : Ω → ℕ
  price : Ω → ℕ
  emb : Ξ → Ω
  /-- a coherent name's price: chosen; below a circuit's gate count only queries are meaningful -/
  qprice : Ξ → ℕ
  /-- a coherent name's depth, chosen as its price is: the layers of the oracle's answer -/
  qdepth : Ξ → ℕ

/-- No oracle at all. -/
@[expose] public def Arity.empty : Arity Empty Empty := ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩

/-- The coherent names as an arity of their own: widths along `emb`, the coherent price. -/
public abbrev Arity.sub {Ω Ξ : Type} (ar : Arity Ω Ξ) : Arity Ξ Empty :=
  { inLen o := ar.inLen (ar.emb o), outLen o := ar.outLen (ar.emb o), price := ar.qprice
    emb := nofun, qprice := nofun, qdepth := nofun }

/-- A call's steps: query words plus answer words, plus 1, plus the name's price. -/
@[expose] public def callCost {Ω Ξ : Type} (ar : Arity Ω Ξ) (o : Ω) : ℕ :=
  words (ar.inLen o) + words (ar.outLen o) + 1 + ar.price o

/-- Coherent name `o`'s block: how many qubits `x ‖ y` takes. -/
public abbrev Arity.blockWidth {Ω Ξ : Type} (ar : Arity Ω Ξ) (o : Ξ) : ℕ := ar.inLen (ar.emb o) + ar.outLen (ar.emb o)

/-- One exchange under widths `inW outW`: the name, the query, the answer (no price in it). -/
public structure Exchange {Ω : Type} (inW outW : Ω → ℕ) : Type where
  name : Ω
  query : BitVec (inW name)
  answer : BitVec (outW name)

/-- The exchanges so far, latest first. -/
public abbrev Transcript {Ω Ξ : Type} (ar : Arity Ω Ξ) : Type := List (Exchange ar.inLen ar.outLen)

/-- A classical oracle: each answer may depend on the transcript. -/
public abbrev Oracle {Ω Ξ : Type} (ar : Arity Ω Ξ) : Type :=
  (o : Ω) → Transcript ar → BitVec (ar.inLen o) → BitVec (ar.outLen o)

/-- A coherent oracle: a fixed function per coherent name. -/
public abbrev QOracle {Ω Ξ : Type} (ar : Arity Ω Ξ) : Type :=
  (o : Ξ) → BitVec (ar.inLen (ar.emb o)) → BitVec (ar.outLen (ar.emb o))

/-! ## Programs: a list of instructions with a program counter; jumps name literal positions; registers are literals -/

/-- Store instructions: one update of the running program's store; no jump, oracle or qubit. -/
public inductive Prog.Atom : Type where
  /-- data: `d := w`, a 64-bit immediate -/
  | const (d : ℕ) (w : Word)
  /-- data: `d := f a b` -/
  | op (f : Op) (d a b : ℕ)
  /-- address: `a := d` (a data register's value as a natural) -/
  | aset (a d : ℕ)
  /-- data: `d := a mod 2^wordBits` (an address register's value, as its low word) -/
  | aget (d a : ℕ)
  /-- address: `a := a + d` -/
  | aadd (a d : ℕ)
  /-- address: `a := a - d`, stopping at 0 -/
  | asub (a d : ℕ)
  /-- address: `a := b` -/
  | acopy (a b : ℕ)
  /-- address: `a :=` the number spelled by the `l` words at `p` -/
  | ald (a p l : ℕ)
  /-- `d := mem[a]` -/
  | ld (d a : ℕ)
  /-- `mem[a] := d` -/
  | st (a d : ℕ)

/-- A text call's frame registers: those holding the guest's lengths, qubit count, level. -/
public structure Callee.Frame : Type where
  /-- the address register holding the guest's input length in words -/
  ℓ : ℕ
  /-- the address register holding its result length in words -/
  n : ℕ
  /-- the address register holding the number of its new qubits, if it gets any -/
  k : Option ℕ
  /-- the address register holding its level, the guest's one start parameter -/
  lv : ℕ

mutual
/-- What a `call` runs: a name (an oracle or a host's code replies) or a text (a new frame). -/
public inductive Callee : (Ω Ξ : Type) → Type 1 where
  /-- the name `o`: query words at the buffer, the answer right after -/
  | name {Ω Ξ : Type} (o : Ω) : Callee Ω Ξ
  /-- guest `A` in a new frame; finite name types; width and frame registers, embedding, bindings -/
  | text {Ω Ξ Ω' Ξ' : Type} [fΩ : Fintype Ω'] [fΞ : Fintype Ξ'] [dΩ : DecidableEq Ω'] [dΞ : DecidableEq Ξ']
      (wid : Ω' → ℕ × ℕ) (emb : Ξ' → Ω') (A : Prog Ω' Ξ') (h : Ω' → Binding Ω Ξ Ω) (hq : Ξ' → Binding Ω Ξ Ξ)
      (fr : Callee.Frame) : Callee Ω Ξ
/-- What a host says a guest's name means (`N`: `Ω` if the name is classical, `Ξ` if coherent). -/
public inductive Binding : (Ω Ξ N : Type) → Type 1 where
  /-- my code, on my store; query after input and result, answer at a₀ (coherent: a lent block) -/
  | code {Ω Ξ N : Type} (P : Prog Ω Ξ) : Binding Ω Ξ N
  /-- the same as my name `o`, at `o`'s widths whatever `wid` says (`wid` is still paid) -/
  | same {Ω Ξ N : Type} (o : N) : Binding Ω Ξ N
/-- Instructions over classical names `Ω` and coherent names `Ξ` (no widths in the text). -/
public inductive Instr : (Ω Ξ : Type) → Type 1 where
  /-- a store instruction: its effect is `Atom.act`, its charge `Atom.cost` -/
  | atom {Ω Ξ : Type} (a : Prog.Atom) : Instr Ω Ξ
  /-- continue at position `t` if address registers `a` and `b` are equal (else at the next) -/
  | aje {Ω Ξ : Type} (a b t : ℕ) : Instr Ω Ξ
  /-- call `c` on the buffer at address register `a`: arguments there, results right after -/
  | call {Ω Ξ : Type} (c : Callee Ω Ξ) (a : ℕ) : Instr Ω Ξ
  /-- `g` on the own qubits named in address registers `rs` (distinct, else nothing) -/
  | qgate {Ω Ξ : Type} (g : Gate) (rs : Fin g.numQubits → ℕ) : Instr Ω Ξ
  /-- measure own qubit `a` (an address register) into data register `d` (none such: 0) -/
  | measure {Ω Ξ : Type} (d a : ℕ) : Instr Ω Ξ
  /-- ask coherent `o` on own qubits `a…` (`x`, then `y`); ill-formed: no query -/
  | qcall {Ω Ξ : Type} (o : Ξ) (a : ℕ) : Instr Ω Ξ
  /-- continue at position `t` (past the end: this program has halted) -/
  | jmp {Ω Ξ : Type} (t : ℕ) : Instr Ω Ξ
  /-- continue at position `t` if data register `c` is zero (else at the next) -/
  | jz {Ω Ξ : Type} (c t : ℕ) : Instr Ω Ξ
/-- A program: instructions, run from position 0; a position past the end has halted. -/
public inductive Prog : (Ω Ξ : Type) → Type 1 where
  | nil {Ω Ξ : Type} : Prog Ω Ξ
  | cons {Ω Ξ : Type} (i : Instr Ω Ξ) (P : Prog Ω Ξ) : Prog Ω Ξ
end

namespace Prog

/-- The instruction at a position, if any. -/
@[expose] public def at? {Ω Ξ : Type} : Prog Ω Ξ → ℕ → Option (Instr Ω Ξ)
  | .nil, _ => none
  | .cons i _, 0 => some i
  | .cons _ P, j + 1 => P.at? j

/-- How many top-level positions: what `Final` reads; no cost (see `length`). -/
@[expose] public def size {Ω Ξ : Type} : Prog Ω Ξ → ℕ
  | .nil => 0
  | .cons _ P => P.size + 1

mutual
/-- The text's length: one per instruction; a called text once, each of its bindings once. -/
@[expose] public def length {Ω Ξ : Type} : Prog Ω Ξ → ℕ
  | .nil => 0
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ A h hq _) _) P =>
      1 + length A + (∑ o, bindingLength (h o)) + (∑ o, bindingLength (hq o)) + length P
  | .cons _ P => 1 + length P
/-- A binding's length: its code's, or 1. -/
@[expose] public def bindingLength {Ω Ξ N : Type} : Binding Ω Ξ N → ℕ
  | .code P => length P
  | .same _ => 1
end

/-! Bindings of coherent names are not read: a classical guest never calls them -/

mutual
/-- No quantum instruction: no gate, measurement, coherent call, or call that takes qubits. -/
@[expose] public def classical {Ω Ξ : Type} : Prog Ω Ξ → Bool
  | .nil => true
  | .cons (.qgate ..) _ | .cons (.measure ..) _ | .cons (.qcall ..) _ => false
  | .cons (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) _ _ A h _ fr) _) P =>
      fr.k.isNone && classical A && decide (∀ o, bindingClassical (h o)) && classical P
  | .cons _ P => classical P
/-- A binding's code, if any, is classical. -/
@[expose] public def bindingClassical {Ω Ξ N : Type} : Binding Ω Ξ N → Bool
  | .code P => classical P
  | .same _ => true
end

/-! ### Configurations: the running activation, one call stack, the live stores -/

/-- A store: data registers (words), address registers (naturals), memory. -/
public structure Store : Type where
  regs : ℕ → Word := fun _ => 0
  aregs : ℕ → ℕ := fun _ => 0
  mem : ℕ → Word := fun _ => 0
  /-- the run's input (a guest: 0), never written: a cell that still holds it takes no space -/
  input : ℕ → Word := fun _ => 0

/-- The space a natural held by the machine weighs: the words its `bitLen` bits take (≥ 1). -/
@[expose] public def wt (a : ℕ) : ℕ := words (bitLen a)

/-- The words of a frame record: address, lengths, and each name's query and answer width. -/
@[expose] public def frameWords {Ω' : Type} [Fintype Ω'] (inW outW : Ω' → ℕ) (v ℓ n : ℕ) : ℕ :=
  wt v + wt ℓ + wt n + ∑ o, (wt (inW o) + wt (outW o))

/-- Steps to enter a guest: 1, the words copied (input, result, `lv`, record), the qubits. -/
@[expose] public def entryCost {Ω' : Type} [Fintype Ω'] (inW outW : Ω' → ℕ) (v ℓ n k' lv : ℕ) : ℕ :=
  1 + ℓ + n + frameWords inW outW v ℓ n + k' + wt lv

/-- A store instruction's effect, every write by `writeAt`; an address register holds a natural. -/
@[expose] public def Atom.act : Atom → Store → Store
  | .const d v, C => { C with regs := writeAt C.regs d [v] }
  | .op f d r₁ r₂, C => { C with regs := writeAt C.regs d [f.eval (C.regs r₁) (C.regs r₂)] }
  | .aset r d, C => { C with aregs := writeAt C.aregs r [(C.regs d).toNat] }
  | .aget d r, C => { C with regs := writeAt C.regs d [BitVec.ofNat wordBits (C.aregs r)] }
  | .aadd r d, C => { C with aregs := writeAt C.aregs r [C.aregs r + (C.regs d).toNat] }
  | .asub r d, C => { C with aregs := writeAt C.aregs r [C.aregs r - (C.regs d).toNat] }
  | .acopy r r', C => { C with aregs := writeAt C.aregs r [C.aregs r'] }
  | .ald r p l, C => { C with aregs := writeAt C.aregs r [wordsNum (readWords C.mem (C.aregs p) (C.aregs l))] }
  | .ld d r, C => { C with regs := writeAt C.regs d [C.mem (C.aregs r)] }
  | .st r d, C => { C with mem := writeAt C.mem (C.aregs r) [C.regs d] }

/-- Charge in steps: 1; `acopy` pays the address's words, `ald` 1 and the words it loads. -/
@[expose] public def Atom.cost : Atom → Store → ℕ
  | .acopy _ r, C => wt (C.aregs r)
  | .ald _ _ l, C => 1 + C.aregs l
  | _, _ => 1

/-- Footprint: changed cells and nonzero data registers 1, address registers `wt value`. -/
@[expose] public noncomputable def Store.fp (C : Store) : ℕ :=
  {a | C.mem a ≠ C.input a}.ncard + {d | C.regs d ≠ 0}.ncard +
    ∑ᶠ j, if C.aregs j ≠ 0 then wt (C.aregs j) else 0

/-- A run's start store: `input` from address 0; `ps` in address registers 1, 2, …; all else 0. -/
@[expose] public def Store.start (ps : List ℕ) (input : List Word) : Store :=
  { mem := writeAt (fun _ => 0) 0 input, input := writeAt (fun _ => 0) 0 input, aregs := writeAt (fun _ => 0) 1 ps }

/-- A guest's start: `C`'s `ℓ` words at `v`, copied (they take space), and the parameter `lv`. -/
@[expose] public def Store.guest (C : Store) (v ℓ lv : ℕ) : Store :=
  { Store.start [lv] (readWords C.mem v ℓ) with input := fun _ => 0 }

/-- The store with the words `ws` written from address `v`. -/
public abbrev Store.write (C : Store) (v : ℕ) (ws : List Word) : Store := { C with mem := writeAt C.mem v ws }

/-- The store once the answer to an `n`-bit query at `v` is written right after the query. -/
@[expose] public def Store.answered (C : Store) (v n : ℕ) {m : ℕ} (ans : BitVec m) : Store :=
  C.write (v + words n) (toWords ans)

public section
mutual
/-- What a name means to a running program: a real oracle (one of `N`), or code. -/
inductive Import (Ω₀ Ξ₀ : Type) : (N : Type) → Type 1 where
  /-- the run's oracle `o` -/
  | oracle {N : Type} (o : N) : Import Ω₀ Ξ₀ N
  /-- activation `h`, ready to run; a classical query goes to `buf` in its store; widths in bits -/
  | code {N : Type} (h : Act Ω₀ Ξ₀) (buf inLen outLen : ℕ) : Import Ω₀ Ξ₀ N
/-- An activation: program, position, qubit window and width, number of its store, imports. -/
structure Act (Ω₀ Ξ₀ : Type) : Type 1 where
  {Ω Ξ : Type}
  prog : Prog Ω Ξ
  pc : ℕ
  win : ℕ → ℕ
  w : ℕ
  store : ℕ
  names : Ω → Import Ω₀ Ξ₀ Ω₀
  qnames : Ξ → Import Ω₀ Ξ₀ Ξ₀
end
end

/-- At position `t`. -/
public abbrev Act.goto {Ω₀ Ξ₀ : Type} (a : Act Ω₀ Ξ₀) (t : ℕ) : Act Ω₀ Ξ₀ := { a with pc := t }

/-- A stack frame: the caller, where its result goes, what the call took (its return frees it). -/
public structure StackFrame (Ω₀ Ξ₀ : Type) : Type 1 where
  caller : Act Ω₀ Ξ₀
  /-- the result: `bits` bits, to address `dst` of the caller's store -/
  (dst bits : ℕ)
  /-- new stores (a guest's: 1), new qubits, the words of the call's record -/
  (stores qubits record : ℕ)

/-- The classical part: running activation, call stack, live stores (oldest first), transcript. -/
public structure Control (Ω₀ Ξ₀ : Type) (χ : Type) : Type 1 where
  a : Act Ω₀ Ξ₀
  stack : List (StackFrame Ω₀ Ξ₀)
  stores : List Store
  side : χ

/-- The running activation's store. -/
@[expose] public def Control.C {Ω₀ Ξ₀ χ : Type} (c : Control Ω₀ Ξ₀ χ) : Store := c.stores.getD c.a.store {}

/-- A configuration: its classical part and the bank. -/
public structure Cfg (Ω₀ Ξ₀ : Type) (χ : Type) : Type 1 extends Control Ω₀ Ξ₀ χ where
  bank : QBank

/-- A run's start: every name is the oracle of that name; one store, no call, no qubit. -/
public abbrev Cfg.start {Ω Ξ χ : Type} (P : Prog Ω Ξ) (ps : List ℕ) (input : List Word) (x : χ) : Cfg Ω Ξ χ :=
  ⟨⟨⟨P, 0, id, 0, 0, .oracle, .oracle⟩, [], [.start ps input], x⟩, ⟨0, .basis 0⟩⟩

/-- How many times each name was called: sums, zero and `≤` are name by name. -/
public abbrev Counts (Ω : Type) : Type := Ω → ℕ

/-- One call of `o`. -/
@[expose] public def Counts.once {Ω : Type} [DecidableEq Ω] (o : Ω) : Counts Ω := fun o' => if o' = o then 1 else 0

/-! Depth is metered, not priced, from the bank's one event log across all frames (a guest's acts and those
of its hosts' code interleave). A classical run logs no act: depth 0. -/

/-- What a step did to the bank's qubits, by position. -/
public inductive QEvent : Type where
  /-- `d` layers on positions `qs` together (a gate: 1; an oracle's coherent answer: `qdepth`) -/
  | act (d : ℕ) (qs : List ℕ)
  /-- position `q` measured -/
  | read (q : ℕ)
  /-- positions `≥ W` are no more (traced out at a return) -/
  | gone (W : ℕ)

/-! Live: from an act until read or gone. An act lays `d` layers past the deepest live one it touches; the idle do not
age. Reading a live one seals the others; an act on a sealed one is `⊤`. -/

/-- The deepest layer along the events (that of a measurement-free episode); `⊤` is feed-forward. -/
@[expose] public def cohDepth : List QEvent → (live : List (ℕ × ℕ)) → (sealed : List ℕ) → ℕ∞
  | [], _, _ => 0
  | .act d qs :: es, live, sealed =>
      if qs.any (· ∈ sealed) then ⊤ else
      let ℓ := d + ((live.filter (·.1 ∈ qs)).map (·.2)).foldr max 0
      max (ℓ : ℕ∞) (cohDepth es (qs.map (·, ℓ) ++ live.filter (·.1 ∉ qs)) sealed)
  | .read q :: es, live, sealed =>
      if live.any (·.1 == q) then cohDepth es [] ((live.map (·.1)).filter (· ≠ q) ++ sealed)
      else cohDepth es live (sealed.filter (· ≠ q))
  | .gone W :: es, live, sealed => cohDepth es (live.filter (·.1 < W)) (sealed.filter (· < W))

/-! A host's depth: per guest episode the guest's layers plus those of its coherent calls' answers, plus its own
circuit; acting on qubits sealed at a guest's readout makes it `⊤` (`cohDepth`) -/

/-- A run's charge: steps, oracle calls per name (classical, coherent), peak space, events. -/
public structure Tally (Ω Ξ : Type) : Type where
  own : ℕ := 0
  calls : Counts (Ω ⊕ Ξ) := 0
  space : ℕ := 0
  events : List QEvent := []

/-- Charges in sequence: steps and calls add, space is the higher mark, events follow on. -/
public instance {Ω Ξ : Type} : Add (Tally Ω Ξ) :=
  ⟨fun s t => ⟨s.own + t.own, s.calls + t.calls, max s.space t.space, s.events ++ t.events⟩⟩

/-- The run is over: the stack is empty and the program has halted. -/
@[expose] public def Control.Final {Ω₀ Ξ₀ χ : Type} (c : Control Ω₀ Ξ₀ χ) : Prop :=
  c.stack = [] ∧ c.a.prog.size ≤ c.a.pc

public instance {Ω₀ Ξ₀ χ : Type} (c : Control Ω₀ Ξ₀ χ) : Decidable c.Final := inferInstanceAs (Decidable (_ ∧ _))

/-- A configuration's footprint: live stores, stack frames' qubits and records. `run` adds the length of the text. -/
@[expose] public noncomputable def Control.fp {Ω₀ Ξ₀ χ : Type} (c : Control Ω₀ Ξ₀ χ) : ℕ :=
  (c.stores.map Store.fp).sum + (c.stack.map fun p => p.qubits + p.record).sum

/-! ### Store instructions, gates, measurements: each one's steps and effect, stated once -/

/-- An instruction's steps, its next store and bank (one per branch), what it did to qubits. -/
public structure Effect : Type where
  steps : ℕ
  outs : List (Store × QBank)
  evs : List QEvent

/-- A store instruction. Steps: `u.cost C`. Effect: one branch, `u.act C`. -/
@[expose] public def atomEffect (u : Atom) (C : Store) (K : QBank) : Effect :=
  ⟨u.cost C, [(u.act C, K)], []⟩

/-- A gate. Steps: 1. Effect: its matrix on those qubits, one layer, if any. -/
@[expose] public noncomputable def qgateEffect (win : ℕ → ℕ) (w : ℕ) (g : Gate)
    (rs : Fin g.numQubits → ℕ) (C : Store) (K : QBank) : Effect :=
  let ix (j : Fin g.numQubits) : ℕ := C.aregs (rs j)
  match qubits win w K.W g.numQubits ix with
  | some q => ⟨1, [(C, ⟨K.W, (onQubits g.mat q.1).conj K.qs⟩)], [.act 1 (List.ofFn fun j => (q.1 j : ℕ))]⟩
  | none => ⟨1, [(C, K)], []⟩

/-- A measurement. Steps: 1. Effect: both branches, bit in `d` (none: 0); position read. -/
@[expose] public def measureEffect (win : ℕ → ℕ) (w d r : ℕ) (C : Store) (K : QBank) : Effect :=
  ⟨1, (match qubits win w K.W 1 (fun _ => C.aregs r) with
    | some q => [false, true].map fun m =>
        ({ C with regs := writeAt C.regs d [if m then 1 else 0] }, ⟨K.W, K.qs.measured (q.1 0) m⟩)
    | none => [({ C with regs := writeAt C.regs d [0] }, K)]),
    if C.aregs r < w then [.read (win (C.aregs r))] else []⟩

/-! ### Transitions: go on, call, return; one step; the run on fuel -/

section Step

variable {Ω₀ Ξ₀ χ : Type}

/-- On to position `t` (the next by default), with store `C`. -/
@[expose] public def Control.advance (c : Control Ω₀ Ξ₀ χ) (C : Store) (t := c.a.pc + 1) : Control Ω₀ Ξ₀ χ :=
  { c with a := c.a.goto t, stores := c.stores.set c.a.store C }

/-- Call: `h` starts; the caller waits for `bits` bits at `dst`; what the call takes is noted. -/
@[expose] public def Control.push (c : Control Ω₀ Ξ₀ χ) (h : Act Ω₀ Ξ₀) (dst bits : ℕ) (new : List Store := [])
    (qubits := 0) (record := 1) : Control Ω₀ Ξ₀ χ :=
  { c with a := h, stack := ⟨c.a, dst, bits, new.length, qubits, record⟩ :: c.stack, stores := c.stores ++ new }

/-- Back from call `p`: its stores are freed, the result at a₀ goes to the caller, who goes on. -/
@[expose] public def Control.pop (c : Control Ω₀ Ξ₀ χ) (p : StackFrame Ω₀ Ξ₀) : Control Ω₀ Ξ₀ χ :=
  let b := { c with a := p.caller, stack := c.stack.tail, stores := c.stores.take (c.stores.length - p.stores) }
  b.advance (b.C.write p.dst (toWords (readBits c.C.mem (c.C.aregs 0) p.bits)))

/-- The words `ws` written at address `buf` of store number `i`. -/
@[expose] public def Control.write (c : Control Ω₀ Ξ₀ χ) (i buf : ℕ) (ws : List Word) : Control Ω₀ Ξ₀ χ :=
  { c with stores := c.stores.modify i (·.write buf ws) }

/-- `h` with the block `b 0, …, b (k - 1)` before its own qubits. -/
@[expose] public def Act.lend (h : Act Ω₀ Ξ₀) (k : ℕ) (b : ℕ → ℕ) : Act Ω₀ Ξ₀ :=
  { h with win i := if i < k then b i else h.win (i - k), w := k + h.w }

/-- Linking: host `a`'s code runs as `a` does; `same o` copies `a`'s own import `mine o`. -/
@[expose] public def Act.link {N N₀ : Type} (a : Act Ω₀ Ξ₀) (mine : N → Import Ω₀ Ξ₀ N₀) (buf m n : ℕ) :
    Binding a.Ω a.Ξ N → Import Ω₀ Ξ₀ N₀
  | .code P => .code { a with prog := P, pc := 0 } buf m n
  | .same o => mine o

variable [DecidableEq Ω₀] [DecidableEq Ξ₀] (ar₀ : Arity Ω₀ Ξ₀) (O : Oracle ar₀) (R : QOracle ar₀)

/-- Return of a halted activation; the call's qubits go (a guest's: logged). No caller: rest. -/
@[expose] public noncomputable def ret (c : Cfg Ω₀ Ξ₀ χ) : Cfg Ω₀ Ξ₀ χ × Tally Ω₀ Ξ₀ :=
  match c.stack with
  | [] => (c, {})
  | p :: _ =>
      let W := c.bank.W - p.qubits
      (⟨c.pop p, ⟨W, c.bank.qs.traceTo W⟩⟩, { own := 1, events := if p.stores = 0 then [] else [.gone W] })

/-- A call on the words at `v`: the oracle answers (`callCost`), or code starts (no price). -/
@[expose] public def call (c : Cfg Ω₀ Ξ₀ (Transcript ar₀)) (v : ℕ) :
    Import Ω₀ Ξ₀ Ω₀ → Cfg Ω₀ Ξ₀ (Transcript ar₀) × Tally Ω₀ Ξ₀
  | .oracle o =>
      let q := readBits c.C.mem v _
      (⟨{ c.advance (c.C.answered v (ar₀.inLen o) (O o c.side q)) with side := ⟨o, q, O o c.side q⟩ :: c.side },
        c.bank⟩, { own := callCost ar₀ o, calls := Counts.once (.inl o) })
  | .code h buf m n =>
      (⟨(c.push h (v + words m) n).write h.store buf (toWords (readBits c.C.mem v m)), c.bank⟩,
        { own := words m + words n + 1 })

/-- A coherent call on own qubits `v…`: as `call`, on the block. Empty or past `w`: no query. -/
@[expose] public noncomputable def qcall (c : Cfg Ω₀ Ξ₀ χ) (v : ℕ) : Import Ω₀ Ξ₀ Ξ₀ → Cfg Ω₀ Ξ₀ χ × Tally Ω₀ Ξ₀
  | .oracle o =>
      let b := ar₀.blockWidth o
      if 0 < b ∧ v + b ≤ c.a.w then
        (⟨c.advance c.C, c.bank.oracle (R o) fun i => c.a.win (v + i)⟩,
          { own := callCost ar₀.sub o, calls := Counts.once (.inr o)
            events := [.act (ar₀.qdepth o) ((List.range b).map fun i => c.a.win (v + i))] })
      else (⟨c.advance c.C, c.bank⟩, { own := callCost ar₀.sub o })
  | .code h _ m n =>
      (⟨if 0 < m + n ∧ v + (m + n) ≤ c.a.w then c.push (h.lend (m + n) fun i => c.a.win (v + i)) 0 0
        else c.advance c.C, c.bank⟩, { own := words m + words n + 1 })

/-- One step: the instruction at the position, or a halted activation's return. -/
@[expose] public noncomputable def step (c : Cfg Ω₀ Ξ₀ (Transcript ar₀)) :
    List (Cfg Ω₀ Ξ₀ (Transcript ar₀) × Tally Ω₀ Ξ₀) :=
  let a := c.a; let C := c.C; let K := c.bank
  let go (e : Effect) := e.outs.map fun r => (⟨c.advance r.1, r.2⟩, { own := e.steps, events := e.evs })
  match a.prog.at? a.pc with
  | none => [ret c]
  | some (.atom u) => go (atomEffect u C K)
  | some (.aje r r' t) => [(⟨c.advance C (if C.aregs r = C.aregs r' then t else a.pc + 1), K⟩, { own := 1 })]
  | some (.call (.name o) r) => [call ar₀ O c (C.aregs r) (a.names o)]
  | some (.call (.text (fΩ := _) (fΞ := _) (dΩ := _) (dΞ := _) wid emb A h hq fr) r) =>
      let v := C.aregs r; let ℓ := C.aregs fr.ℓ; let n := C.aregs fr.n; let lv := C.aregs fr.lv
      let k := fr.k.elim 0 C.aregs
      let inW o := C.aregs (wid o).1; let outW o := C.aregs (wid o).2
      let guest : Act Ω₀ Ξ₀ := ⟨A, 0, (K.W + ·), k, c.stores.length,
        fun o => a.link a.names (v + ℓ + n) (inW o) (outW o) (h o),
        fun o => a.link a.qnames (v + ℓ + n) (inW (emb o)) (outW (emb o)) (hq o)⟩
      [(⟨c.push guest (v + ℓ) (wordBits * n) [C.guest v ℓ lv] k (1 + frameWords inW outW v ℓ n), K.extend k⟩,
        { own := entryCost inW outW v ℓ n k lv })]
  | some (.qgate g rs) => go (qgateEffect a.win a.w g rs C K)
  | some (.measure d r) => go (measureEffect a.win a.w d r C K)
  | some (.qcall o r) => [qcall ar₀ R c (C.aregs r) (a.qnames o)]
  | some (.jmp t) => [(⟨c.advance C t, K⟩, { own := 1 })]
  | some (.jz d t) => [(⟨c.advance C (if C.regs d = 0 then t else a.pc + 1), K⟩, { own := 1 })]

/-- Every branch after `fuel` transitions (≥ 1 step each until halted); space: peak footprint. -/
@[expose] public noncomputable def exec :
    ℕ → Cfg Ω₀ Ξ₀ (Transcript ar₀) → List (Cfg Ω₀ Ξ₀ (Transcript ar₀) × Tally Ω₀ Ξ₀)
  | 0, c => [(c, { space := c.fp })]
  | fuel + 1, c =>
      (step ar₀ O R c).flatMap fun r => (exec fuel r.1).map fun r' => (r'.1, { space := c.fp } + r.2 + r'.2)

end Step

/-! ### Runs: input in memory, parameters in address registers 1…, result at address register 0; `Outcome` is a branch's
report, read field by field, and `Tally` is `exec`'s accumulator -/

/-- A branch's outcome (output, weight 0 unless halted in time; `depth`: its events' `cohDepth`). -/
public structure Outcome (Ω Ξ χ : Type) (m : ℕ) : Type where
  halted : Bool
  out : BitVec m
  side : χ
  weight : ℝ
  cost : ℕ
  calls : Counts (Ω ⊕ Ξ)
  space : ℕ
  depth : ℕ∞

/-- Every outcome of `P`: parameters `ps` (a₁…), no qubit yet, time `T`, `m` bits out. -/
@[expose] public noncomputable def run {Ω Ξ : Type} [DecidableEq Ω] [DecidableEq Ξ] (ar : Arity Ω Ξ) (O : Oracle ar)
    (R : QOracle ar) (P : Prog Ω Ξ) (ps : List ℕ) (T : ℕ) (input : List Word) (m : ℕ) :
    List (Outcome Ω Ξ (Transcript ar) m) :=
  (exec ar O R T (Cfg.start P ps input [])).map fun r =>
    let h := decide (r.1.Final ∧ P.length + (ps.map wt).sum + r.2.own ≤ T)
    ⟨h, if h then readBits r.1.C.mem (r.1.C.aregs 0) m else 0, r.1.side, if h then r.1.bank.qs.trace.re else 0,
      P.length + (ps.map wt).sum + r.2.own, r.2.calls, P.length + r.2.space, cohDepth r.2.events [] []⟩

/-- Weight × payoff, summed: on a `run`, the halted branches' payoff (unhalted weight is 0). -/
@[expose] public noncomputable def haltedPayoff {Ω Ξ χ : Type} {m : ℕ} (pay : Outcome Ω Ξ χ m → ℝ)
    (os : List (Outcome Ω Ξ χ m)) : ℝ :=
  (os.map fun o => o.weight * pay o).sum

end Prog

/-- The result of a classical program on parameters `ps`, time `T`: its one branch's output. -/
@[expose] public noncomputable def Prog.result {Ω : Type} [DecidableEq Ω] (ar : Arity Ω Empty) (O : Oracle ar)
    (P : Prog Ω Empty) (ps : List ℕ) (input : List Word) (m T : ℕ) : BitVec m :=
  ((P.run ar O nofun ps T input m).head?.map (·.out)).getD 0

/-! ## Length expressions: syntax in the level (`n`, constants, `+ * ∸`, `/ k`, `^ k`, `⌊log₂⌋`, `2^(⌊log₂⌋+1)`), each
constructor polynomially bounded; being syntax, a length carries no advice -/

/-- Arithmetic expressions in one variable, the level. -/
public inductive LenExpr : Type where
  | const (k : ℕ) | var
  | add (a b : LenExpr) | mul (a b : LenExpr) | sub (a b : LenExpr)
  | div (a : LenExpr) (k : ℕ) | pow (a : LenExpr) (k : ℕ) | log2 (a : LenExpr) | nextPow2 (a : LenExpr)

/-- Value at `n` (`sub` truncated; `nextPow2 a`: the least `2^j > a` when `a ≥ 1`, and 2 at 0). -/
@[expose] public def LenExpr.eval : LenExpr → ℕ → ℕ
  | .const k, _ => k
  | .var, n => n
  | .add a b, n => a.eval n + b.eval n
  | .mul a b, n => a.eval n * b.eval n
  | .sub a b, n => a.eval n - b.eval n
  | .div a k, n => a.eval n / k
  | .pow a k, n => a.eval n ^ k
  | .log2 a, n => (a.eval n).log2
  | .nextPow2 a, n => Crypto.nextPow2 (a.eval n)

end Crypto
