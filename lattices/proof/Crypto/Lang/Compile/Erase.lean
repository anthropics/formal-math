/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Env
public import Crypto.Asm.Guard
public import Crypto.Asm.LenExpr
import Crypto.Util.ByRecursor

/-! # Expressions and places as arithmetic on the store

Types and proofs are dropped; what is known at compile time is folded. What the code of a term asks for is its
`Demand`: `peak` bounds the naturals that it handles, addresses of variables aside, `addend` the operands of its
arithmetic on addresses (`Arith.addend`). Both are computed from the numbers in the types, or from bounds on them
(`Numbers`). -/

namespace Crypto.Lang

open Asm Magnitude

variable {R W Γ : Ctx} {Q : List Shape} (E : Env) {α : Type}
  [Add α] [Mul α] [Max α] [Min α] [Magnitude α]

/-- The number in the kind of an index or a size. -/
@[expose, simp] public def Kind.num : Kind → ℕ
  | idx m | nat m => m
  | data _ => 0

/-- Values for the numbers in the types: those in the kinds of variables, and sizes. -/
public structure Numbers (α : Type) (R W : Ctx) : Type 1 where
  var : ∀ {k}, Ref R W k → α
  size : ∀ {n}, Sz R W n → α

/-- The numbers themselves. -/
public abbrev Numbers.self : Numbers ℕ R W := ⟨fun {k} _ => k.num, fun {n} _ => n⟩

/-! ## Naturals -/

/-- A bound on the nodes of its arithmetic, the level having `m`. -/
@[expose, simp] public def _root_.Crypto.LenExpr.ops (m : ℕ) : LenExpr → ℕ
  | .const _ => 1
  | .var => m
  | .add a b | .mul a b | .sub a b => a.ops m + b.ops m + 1
  | .div a _ | .log2 a | .nextPow2 a => a.ops m + 2
  | .pow a k => 1 + k * (a.ops m + 1)

/-- A bound on the nodes of its arithmetic. -/
@[expose, simp] public def Ix.ops : Ix R W → ℕ
  | lit _ | idx _ | nat _ | word _ => 2
  | add x y | mul x y | sub x y | div x y | mod x y | diff x y => x.ops + y.ops + 1
  | small x => x.ops + 1
  | len e x => e.ops x.ops

/-- Its low word, and its value if `whole`, is computed without a copy. -/
@[expose, simp] public def Ix.copyFree : Ix R W → (whole : Bool) → Bool
  | lit _, _ | idx _, _ | nat _, _ | word _, _ => true
  | add x y, c => !c && x.copyFree false && y.copyFree false
  | mul x y, c => x.copyFree c && y.copyFree c
  | div x y, _ | mod x y, _ | diff x y, _ => x.copyFree false && y.copyFree false
  | small x, _ => x.copyFree false
  | sub .., _ | len .., _ => false

by_recursor
/-- The value kept in the first cell of a location. -/
@[expose] public def Loc.load : Loc → Arith
  | lit n => .lit n
  | reg r => .reg r
  | areg r => .areg r
  | mem b => .ld (.ofAOp b)

by_recursor eager
/-- The location of a variable. -/
@[expose] public def Ref.loc {k : Kind} : Ref R W k → Loc
  | .r v => v.loc E.R
  | .w v => v.loc E.W

by_recursor eager
/-- The expression on the store. -/
@[expose] public def Ix.erase : Ix R W → Arith
  | lit n => .lit n
  | idx x | nat x => (x.loc E).load
  | word x => (x.loc E).load.mkLow
  | add x y => x.erase.mkAdd y.erase
  | mul x y => x.erase.mkMul y.erase
  | sub x y => x.erase.mkSub y.erase
  | div x y => .mkOp .udiv x.erase y.erase
  | mod x y => .mkOp .urem x.erase y.erase
  | diff x y => .mkOp .sub x.erase y.erase
  | small x => x.erase.mkLow
  | len e x => e.arith x.erase

by_recursor
/-- An upper bound on the value. -/
@[expose] public def Ix.ub (e : Ix R W) (ν : Numbers α R W := by exact .self) : α :=
  match e with
  | lit n => num n
  | nat x => ν.var x
  | idx x => pred (ν.var x)
  | word _ => num maxWord
  | add x y => x.ub ν + y.ub ν
  | mul x y => x.ub ν * y.ub ν
  | sub x _ | diff x _ | div x _ => x.ub ν
  | mod x _ | small x => min (x.ub ν) (num maxWord)
  | len e x => e.peak (x.ub ν)

by_recursor
/-- A bound on the values of the subexpressions that may not fit a word. -/
@[expose] public def Ix.peak (e : Ix R W) (ν : Numbers α R W := by exact .self) : α :=
  match e with
  | lit n => num n
  | nat x | idx x => ν.var x
  | word _ => num 0
  | add x y => max (x.ub ν + y.ub ν) (max (x.peak ν) (y.peak ν))
  | mul x y => max (x.ub ν * y.ub ν) (max (x.peak ν) (y.peak ν))
  | sub x y | diff x y | div x y | mod x y => max (x.peak ν) (y.peak ν)
  | small x => x.peak ν
  | len e x => max (e.peak (x.ub ν)) (x.peak ν)

by_recursor
/-- A bound on the operands of address arithmetic; `added`: the value is one of them. -/
@[expose] public def Ix.addend (e : Ix R W) (added : Bool) (ν : Numbers α R W := by exact .self) : α :=
  match e with
  | add x y => x.addend added ν + y.addend true ν
  | mul x y => max (x.ub ν * y.ub ν) (max (x.addend true ν) (y.addend true ν))
  | sub x y => max (x.addend added ν) (y.addend true ν)
  | div x y | mod x y | diff x y =>
    max (bif added then min (x.ub ν) (num maxWord) else num 0) (max (x.addend false ν) (y.addend false ν))
  | small x => max (bif added then min (x.ub ν) (num maxWord) else num 0) (x.addend false ν)
  | len e x => e.peak (x.addend true ν)
  | lit n => bif added then num n else num 0
  | nat x => bif added then ν.var x else num 0
  | idx x => bif added then pred (ν.var x) else num 0
  | word _ => bif added then num maxWord else num 0

/-- What a term or a piece of straight-line code asks for. -/
public structure Demand (α : Type) : Type where
  /-- a bound on the nodes of a term, on the length of code -/
  size : ℕ
  /-- no address is copied: a part starts where the whole does -/
  copyFree : Bool
  (peak addend : α)

/-- What several ask for, one after the other; `l f` lists their fields `f`, so that one field is evaluated alone. -/
@[expose] public def Demand.join (l : ∀ {β : Type}, (Demand α → β) → List β) : Demand α :=
  ⟨(l (·.size)).sum, (l (·.copyFree)).foldr and true, (l (·.peak)).foldr max (num 0), (l (·.addend)).foldr max (num 0)⟩

/-! ## Places -/

eager_def
/-- The offset of entry `i`. -/
@[expose] public def Stride.scale {n : ℕ} {s : Shape} (z : Stride R W n s) (i : Arith) : Arith :=
  if z.small then (i.mkMul (z.z.e.erase E)).mkLow else i.mkMul (z.z.e.erase E)

/-- The addend of the offset of an entry whose index has addend `i`. -/
@[expose] public def Stride.addend {n : ℕ} {s : Shape} (z : Stride R W n s) (i : α)
    (ν : Numbers α R W := by exact .self) : α :=
  max (bif z.small then short (n * s.size) else i * ν.size z.z) (max i (z.z.e.addend true ν))

by_recursor eager
/-- The offset of the part. -/
@[expose] public def Step.erase : {s t : Shape} → Step R W s t → Arith
  | _, _, fst | _, _, iso _ | _, _, sized _ => .lit 0
  | _, _, snd z => z.e.erase E
  | _, _, elem i z | _, _, slice _ i z => z.scale E (i.e.erase E)

by_recursor
/-- What the offset asks for. -/
@[expose] public def Step.demand : {s t : Shape} → Step R W s t → (ν : Numbers α R W := by exact .self) → Demand α
  | _, _, fst, _ | _, _, iso _, _ | _, _, sized _, _ => ⟨1, true, num 0, num 0⟩
  | _, _, snd z, ν => ⟨z.e.ops, false, z.e.peak ν, z.e.addend true ν⟩
  | _, _, elem i z, ν | _, _, slice _ i z, ν =>
    ⟨i.e.ops + z.z.e.ops + 2, false, max (i.e.peak ν) (z.z.e.peak ν), z.addend (i.e.addend true ν) ν⟩

/-- A location and, if it is in memory, an offset. -/
public structure Access : Type where
  loc : Loc
  off : Arith := .lit 0

/-- Further on by `x` cells. -/
@[expose] public def Access.shift (a : Access) (x : Arith) : Access := ⟨a.loc, a.off.mkAdd x⟩

/-- The address. -/
@[expose] public def Access.addr (a : Access) : Arith := (Arith.ofAOp a.loc.base).mkAdd a.off

/-- The value kept in the first cell. -/
@[expose] public def Access.load : Access → Arith
  | ⟨.mem b, off⟩ => .ld (Access.addr ⟨.mem b, off⟩)
  | ⟨l, _⟩ => l.load

/-- A location that names the place, in address register `t` if the address is computed. -/
@[expose] public def Access.bind (t td ta : ℕ) : Access → Block × Loc
  | ⟨.mem b, .lit 0⟩ => ([], .mem b)
  | ⟨.mem (.lit b), .lit o⟩ => ([], .mem (.lit (b + o)))
  | ⟨.mem b, off⟩ => ((Access.addr ⟨.mem b, off⟩).toA t td ta, .mem (.reg t))
  | ⟨l, _⟩ => ([], l)

/-- Store `x` in the first cell; `fresh` says that `x` does not read it. -/
@[expose] public def Access.store (a : Access) (fresh : Bool) (x : Arith) (td ta : ℕ) : Block :=
  match a.loc with
  | .lit _ => []
  | .reg r => x.toD r td ta
  | .areg r => if fresh then x.toA r td ta else x.assignA r td ta
  | .mem _ =>
    let v := x.opnd td ta
    let b := a.addr.addr (td + 1) ta
    v.1 ++ b.1 ++ [.atom (.st b.2 v.2)]

section
variable {k₀ k : Kind} {s : Shape}

by_recursor eager
/-- How to reach the part of what is kept at `l`. -/
@[expose] public def Path.erase (l : Loc) : {k : Kind} → Path R W k₀ k → Access
  | _, nil => ⟨l, .lit 0⟩
  | _, snoc p st => (p.erase l).shift (st.erase E)
termination_by structural _ p => p

by_recursor
/-- What the offset asks for. -/
@[expose] public def Path.demand : {k : Kind} → Path R W k₀ k → (ν : Numbers α R W := by exact .self) → Demand α
  | _, nil, _ => ⟨3, true, num 0, num 0⟩
  | _, snoc p st, ν => let a := p.demand ν; let b := st.demand ν
    ⟨a.size + b.size + 1, a.copyFree && b.copyFree, max a.peak b.peak, a.addend + b.addend⟩
termination_by structural _ p => p

eager_def
/-- How to reach a place whose context is kept at `L`. -/
@[expose] public def Place.erase (L : List Loc) (p : Place R W Γ k) : Access := p.path.erase E (p.v.loc L)

/-- The pointer to the qubits of a variable, as a location in memory. -/
public abbrev Env.pointer (v : Var Q s) : Loc := .mem (v.loc E.Q).base

eager_def
/-- How to reach wires. -/
@[expose] public def Wires.erase (q : Wires R W Q s) : Access := q.path.erase E (E.pointer q.v)

end

by_recursor eager
/-- How to reach a source. -/
@[expose] public def Src.erase : {k : Kind} → Src R W k → Access
  | _, r p => p.erase E E.R
  | _, w p => p.erase E E.W
  | _, word c => ⟨.lit c.toNat, .lit 0⟩
  | _, idx i => ⟨.lit i, .lit 0⟩
  | _, nat k => ⟨.lit k, .lit 0⟩

by_recursor
/-- What the offset asks for. -/
@[expose] public def Src.demand : {k : Kind} → Src R W k → (ν : Numbers α R W := by exact .self) → Demand α
  | _, r p, ν | _, w p, ν => p.path.demand ν
  | _, word _, _ | _, idx _, _ | _, nat _, _ => ⟨3, true, num 0, num 0⟩

/-! ## Words and conditions -/

by_recursor eager
/-- The expression on the store. -/
@[expose] public def WExp.erase : WExp R W → Arith
  | get p => (p.erase E).load.mkLow
  | ix e => (e.e.erase E).mkLow
  | op f x y => .mkOp f x.erase y.erase

by_recursor
/-- What it asks for. -/
@[expose] public def WExp.demand : WExp R W → (ν : Numbers α R W := by exact .self) → Demand α
  | get p, ν => { p.demand ν with size := (p.demand ν).size + 1 }
  | ix e, ν => ⟨e.e.ops + 1, e.e.copyFree false, e.e.peak ν, e.e.addend false ν⟩
  | op _ x y, ν => let a := x.demand ν; let b := y.demand ν
    ⟨a.size + b.size + 1, a.copyFree && b.copyFree, max a.peak b.peak, max a.addend b.addend⟩

by_recursor eager
/-- The condition as code. -/
@[expose] public def Cond.guard : Cond R W → Guard
  | zero e => .zero E.nd E.na (e.erase E)
  | eq x y => .eq E.nd E.na (x.e.erase E) (y.e.erase E)
  | lt x y => .lt E.nd E.na (x.e.erase E) (y.e.erase E)
  | not c => c.guard.not

by_recursor
/-- What the test asks for. -/
@[expose] public def Cond.demand : Cond R W → (ν : Numbers α R W := by exact .self) → Demand α
  | zero e, ν => { e.demand ν with size := 2 * (e.demand ν).size + 1 }
  | eq x y, ν => ⟨2 * (x.e.ops + y.e.ops + 3) + 1, x.e.copyFree true && y.e.copyFree true,
      max (x.e.peak ν) (y.e.peak ν), max (x.e.addend false ν) (y.e.addend false ν)⟩
  | lt x y, ν => ⟨2 * (x.e.ops + y.e.ops + 3) + 1, false, max (x.e.peak ν) (y.e.peak ν),
      max (x.e.addend true ν) (y.e.addend false ν)⟩
  | not c, ν => c.demand ν

end Crypto.Lang
