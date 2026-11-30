/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.WriteSet
public import Crypto.Asm.Macro
import Crypto.Util.ByRecursor

/-! # Arithmetic expressions and their code

Expressions over the store with values in ℕ, compiled to straight-line code that leaves the value in a data register
(modulo `2^64`) or in an address register. Costs are stated at a bound `T` on the values handled and a bound
`N` on the operands of arithmetic on addresses. -/

namespace Crypto.Asm

open Prog (Store)

/-- Expressions over the store. -/
public inductive Arith : Type where
  | lit (n : ℕ)
  /-- a data register -/
  | reg (r : ℕ)
  /-- an address register -/
  | areg (r : ℕ)
  /-- the memory word at an address -/
  | ld (a : Arith)
  /-- a word operation on the low words -/
  | op (f : Op) (x y : Arith)
  | add (x y : Arith)
  | mul (x y : Arith)
  /-- truncated subtraction -/
  | sub (x y : Arith)
  /-- the low word -/
  | low (x : Arith)
  /-- division by a literal -/
  | div (x : Arith) (k : ℕ)
  | log2 (x : Arith)
  /-- the least power of two above -/
  | nextPow2 (x : Arith)

namespace Arith

/-- The value. -/
@[expose] public def eval (C : Store) : Arith → ℕ
  | lit n => n
  | reg r => (C.regs r).toNat
  | areg r => C.aregs r
  | ld a => (C.mem (a.eval C)).toNat
  | op f x y => (f.eval (.ofNat _ (x.eval C)) (.ofNat _ (y.eval C))).toNat
  | add x y => x.eval C + y.eval C
  | mul x y => x.eval C * y.eval C
  | sub x y => x.eval C - y.eval C
  | low x => x.eval C % 2 ^ wordBits
  | div x k => x.eval C / k
  | log2 x => (x.eval C).log2
  | nextPow2 x => Crypto.nextPow2 (x.eval C)

/-- Every subexpression's value is at most `T` or fits a word. -/
@[expose] public def Bounded (T : ℕ) (C : Store) : Arith → Prop
  | lit n => Cheap T n
  | reg _ => True
  | areg r => Cheap T (C.aregs r)
  | ld a | low a | log2 a => a.Bounded T C
  | div x k => x.Bounded T C ∧ Cheap T k
  | nextPow2 x => x.Bounded T C ∧ Cheap T (Crypto.nextPow2 (x.eval C))
  | op _ x y | sub x y => x.Bounded T C ∧ y.Bounded T C
  | add x y => x.Bounded T C ∧ y.Bounded T C ∧ Cheap T (x.eval C + y.eval C)
  | mul x y => x.Bounded T C ∧ y.Bounded T C ∧ Cheap T (x.eval C * y.eval C)

/-- A bound on the operands of address arithmetic; `added`: the value is one of them. -/
@[expose] public def addend (C : Store) : Arith → (added : Bool) → ℕ
  | add x y, b => x.addend C b + y.addend C true
  | mul x y, _ => max (x.eval C * y.eval C) (max (x.addend C true) (y.addend C true))
  | sub x y, b => max (x.addend C b) (y.addend C true)
  | div x k, _ => max k (x.addend C true)
  | log2 x, _ => x.addend C true
  | nextPow2 x, _ => max (Crypto.nextPow2 (x.eval C)) (x.addend C true)
  | e@(ld x), b | e@(low x), b => max (bif b then e.eval C else 0) (x.addend C false)
  | e@(op _ x y), b => max (bif b then e.eval C else 0) (max (x.addend C false) (y.addend C false))
  | e@(lit _), b | e@(reg _), b | e@(areg _), b => bif b then e.eval C else 0

/-- It reads data registers below `td` and address registers below `ta` only. -/
@[expose] public def Below (td ta : ℕ) : Arith → Prop
  | lit _ => True
  | reg r => r < td
  | areg r => r < ta
  | ld a | low a | div a _ | log2 a | nextPow2 a => a.Below td ta
  | op _ x y | add x y | mul x y | sub x y => x.Below td ta ∧ y.Below td ta

by_recursor
/-- The value fits a word, by the form of the expression. -/
@[expose] public def isWord : Arith → Bool
  | lit n => n < 2 ^ wordBits
  | reg _ | ld _ | op .. | low _ => true
  | _ => false

/-- An address operand as an expression. -/
@[expose] public def ofAOp : AOp → Arith
  | .reg r => areg r
  | .lit n => lit n

/-! ## Constructors that fold literals -/

/-- `x + y` -/
@[expose] public def mkAdd : Arith → Arith → Arith
  | lit a, lit b => lit (a + b)
  | x, lit 0 | lit 0, x => x
  | add x (lit a), lit b => add x (lit (a + b))
  | x, y => add x y

/-- `x * y` -/
@[expose] public def mkMul : Arith → Arith → Arith
  | lit a, lit b => lit (a * b)
  | x, lit 1 | lit 1, x => x
  | x, y => mul x y

/-- `x - y` -/
@[expose] public def mkSub : Arith → Arith → Arith
  | lit a, lit b => lit (a - b)
  | x, lit 0 => x
  | x, y => sub x y

/-- `f x y` -/
@[expose] public def mkOp (f : Op) : Arith → Arith → Arith
  | lit a, lit b => lit (f.eval (.ofNat _ a) (.ofNat _ b)).toNat
  | x, y => op f x y

/-- `x % 2^64` -/
@[expose] public def mkLow (x : Arith) : Arith := if x.isWord then x else low x

/-- `x / k` -/
@[expose] public def mkDiv : Arith → ℕ → Arith
  | lit a, k => lit (a / k)
  | x, k => if x.isWord && k < 2 ^ wordBits then op .udiv x (lit k) else div x k

/-- `⌊log₂ x⌋` -/
@[expose] public def mkLog2 : Arith → Arith
  | lit a => lit a.log2
  | x => log2 x

/-- The least power of two above `x`. -/
@[expose] public def mkNextPow2 : Arith → Arith
  | lit a => lit (Crypto.nextPow2 a)
  | x => nextPow2 x

/-! ## Code -/

/-- The ways to compute one expression, given the first free data and address registers. -/
public structure Gen : Type where
  /-- the low word into a data register, which the expression may read -/
  toD : (d td ta : ℕ) → Block
  /-- the value into an address register that the expression does not read -/
  toA : (a td ta : ℕ) → Block
  /-- add the value to an address register that the expression does not read, unless it is a word -/
  addTo : (a td ta : ℕ) → Block

/-- The low word as an operand, from the code `toD` into a data register. -/
@[expose] public def wordOperand (toD : (d td ta : ℕ) → Block) (td ta : ℕ) : Arith → Block × DOp
  | lit n => ([], .lit (.ofNat _ n))
  | reg r => ([], .reg r)
  | _ => (toD td (td + 1) ta, .reg td)

/-- The low word as an operand. -/
public abbrev Gen.opnd (g : Gen) : (td ta : ℕ) → Arith → Block × DOp := wordOperand g.toD

/-- The value as an operand. -/
@[expose] public def Gen.addr (g : Gen) (td ta : ℕ) : Arith → Block × AOp
  | lit n => ([], .lit n)
  | areg r => ([], .reg r)
  | _ => (g.toA ta td (ta + 1), .reg ta)

/-- An expression whose value is a word, from its code into a data register. -/
@[expose] public def Gen.ofWord (e : Arith) (toD : (d td ta : ℕ) → Block) : Gen :=
  let x (td ta : ℕ) := wordOperand toD td ta e
  ⟨toD, fun a td ta => (x td ta).1 ++ [.atom (.aset a (x td ta).2)],
    fun a td ta => (x td ta).1 ++ [.atom (.aadd a (x td ta).2)]⟩

/-- An expression from its code into an address register. -/
@[expose] public def Gen.ofAddr (toA : (a td ta : ℕ) → Block) : Gen :=
  ⟨fun d td ta => toA ta td (ta + 1) ++ [.atom (.aget d (.reg ta))], toA,
    fun a td ta => toA ta td (ta + 1) ++ [.addA a (.reg ta) td (ta + 1)]⟩

/-- An expression computed by the routine `m` from the value of `x`. -/
@[expose] public def Gen.ofMacro (g : Gen) (x : Arith) (m : ℕ → AOp → ℕ → ℕ → Macro) : Gen :=
  .ofAddr fun a td ta => (g.addr td ta x).1 ++ [m a (g.addr td ta x).2 td (ta + 1)]

/-- `d := f x y` -/
@[expose] public def binop (f : Op) (x y : Arith) (gx gy : Gen) (d td ta : ℕ) : Block :=
  let a := gx.opnd td ta x
  let b := gy.opnd (td + 1) ta y
  a.1 ++ b.1 ++ [.atom (.op f d a.2 b.2)]

/-- `a := a - y` -/
@[expose] public def Gen.subFrom (g : Gen) (y : Arith) (a td ta : ℕ) : Block :=
  if y.isWord then (g.opnd td ta y).1 ++ [.atom (.asub a (g.opnd td ta y).2)]
  else (g.addr td ta y).1 ++ [.subA a (g.addr td ta y).2 td (ta + 1)]

/-- `a := a + x * y` -/
@[expose] public def mulAdd (x y : Arith) (gx gy : Gen) (a td ta : ℕ) : Block :=
  if x.isWord && y.isWord then
    (gx.opnd td ta x).1 ++ (gy.opnd (td + 1) ta y).1 ++
      [.mulAddD a (gx.opnd td ta x).2 (gy.opnd (td + 1) ta y).2 (td + 2)]
  else
    (gx.addr td ta x).1 ++ (gy.addr td (ta + 1) y).1 ++
      [.mulAddA a (gx.addr td ta x).2 (gy.addr td (ta + 1) y).2 td (ta + 2)]

by_recursor
/-- The code of an expression. -/
@[expose] public def gen : Arith → Gen
  | lit n =>
    if n < 2 ^ wordBits then .ofWord (lit n) fun d _ _ => [.atom (.mov d (.lit (.ofNat _ n)))]
    else ⟨fun d _ _ => [.atom (.mov d (.lit (.ofNat _ n)))], fun a _ _ => [.atom (.acopy a (.lit n))],
      fun a td ta => [.addA a (.lit n) td ta]⟩
  | reg r => .ofWord (reg r) fun d _ _ => if d = r then [] else [.atom (.mov d (.reg r))]
  | areg r => ⟨fun d _ _ => [.atom (.aget d (.reg r))], fun a _ _ => [.atom (.acopy a (.reg r))],
      fun a td ta => [.addA a (.reg r) td ta]⟩
  | ld a => .ofWord (ld a) fun d td ta => (a.gen.addr td ta a).1 ++ [.atom (.ld d (a.gen.addr td ta a).2)]
  | op f x y => .ofWord (op f x y) (binop f x y x.gen y.gen)
  | low x => .ofWord (low x) x.gen.toD
  | add x y => ⟨binop .add x y x.gen y.gen,
      fun a td ta => if x.isWord then y.gen.toA a td ta ++ x.gen.addTo a td ta
        else x.gen.toA a td ta ++ y.gen.addTo a td ta,
      fun a td ta => x.gen.addTo a td ta ++ y.gen.addTo a td ta⟩
  | mul x y => ⟨binop .mul x y x.gen y.gen,
      fun a td ta => .atom (.aset a (.lit 0)) :: mulAdd x y x.gen y.gen a td ta, mulAdd x y x.gen y.gen⟩
  | sub x y => .ofAddr fun a td ta => x.gen.toA a td ta ++ y.gen.subFrom y a td ta
  | div x k =>
    if k = 0 then .ofAddr fun a _ _ => [.atom (.aset a (.lit 0))] else x.gen.ofMacro x fun a b => .divA a b k
  | log2 x => x.gen.ofMacro x .log2A
  | nextPow2 x => x.gen.ofMacro x .nextPow2A

variable (e : Arith)

/-- `d := e mod 2^64` -/
public abbrev toD (d td ta : ℕ) : Block := e.gen.toD d td ta

/-- `a := e`, for `a` not read by `e` -/
public abbrev toA (a td ta : ℕ) : Block := e.gen.toA a td ta

/-- `a := a + e`, for `a` not read by `e` -/
public abbrev addTo (a td ta : ℕ) : Block := e.gen.addTo a td ta

/-- `a := a - e` -/
public abbrev subFrom (a td ta : ℕ) : Block := e.gen.subFrom e a td ta

/-- An operand holding `e mod 2^64`, and the code that computes it. -/
public abbrev opnd (td ta : ℕ) : Block × DOp := e.gen.opnd td ta e

/-- An operand holding `e`, and the code that computes it. -/
public abbrev addr (td ta : ℕ) : Block × AOp := e.gen.addr td ta e

/-- `a := e`, where `e` may read `a`. -/
@[expose] public def assignA (a td ta : ℕ) : Block :=
  let general := if e.isWord then e.toA a td ta else (e.addr td ta).1 ++ [.atom (.acopy a (e.addr td ta).2)]
  match e with
  | add (areg r) y => if r = a ∧ y.isWord then y.addTo a td ta else general
  | sub (areg r) y => if r = a ∧ y.isWord then y.subFrom a td ta else general
  | _ => general

end Arith

end Crypto.Asm
