/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Asm.Subst
import Crypto.Util.ByRecursor

/-! # Arithmetic on address registers; straight-line code

Constant time on operands below `2^64`, proportional to `N / 2^64` up to `N`; temporaries start at `td` and `ta`. -/

namespace Crypto.Asm

open Prog (awt)
open Code

namespace Macro

/-- `2^63` -/
public abbrev half : DOp := .lit (1 <<< 63)

/-- `a := a + 2^64` -/
@[expose] public def addBase (a : ℕ) : Code Empty Empty := atom (.aadd a half) ;; atom (.aadd a half)

/-- `c`, `b / 2^64` times, with `t` counting up from `b % 2^64`. -/
@[expose] public def timesHigh (t : ℕ) (b : AOp) (c : Code Empty Empty) : Code Empty Empty :=
  whileNot (.eq (.reg t) b) (addBase t ;; c)

/-- `a := a + b` -/
@[expose] public def add (a : ℕ) (b : AOp) (td ta : ℕ) : Code Empty Empty :=
  atom (.aget td b) ;; atom (.aadd a (.reg td)) ;; atom (.aset ta (.reg td)) ;; timesHigh ta b (addBase a)

/-- `a := a - b`, stopping at 0 -/
@[expose] public def sub (a : ℕ) (b : AOp) (td ta : ℕ) : Code Empty Empty :=
  atom (.aget td b) ;; atom (.asub a (.reg td)) ;; atom (.aset ta (.reg td)) ;;
    timesHigh ta b (atom (.asub a half) ;; atom (.asub a half))

/-- `u x` for words `x` that add up to `n` -/
@[expose] public def inWords (u : DOp → Atom) (n : ℕ) : Code Empty Empty :=
  Nat.repeat (seq (atom (u (.lit (.ofNat _ maxWord))))) (n / maxWord) (atom (u (.lit (.ofNat _ (n % maxWord)))))

/-- A literal below this bound is added or subtracted word by word, in at most 129 steps. -/
public abbrev shortLit : ℕ := 2 ^ 71

/-- `u x` for the words `x` of a short literal, else `c` -/
@[expose] public def orInWords (u : DOp → Atom) (c : Code Empty Empty) : AOp → Code Empty Empty
  | .lit n => if n < shortLit then inWords u n else c
  | .reg _ => c

/-- The instructions executed to add or subtract an operand that is at most `N`. -/
@[expose] public def addSteps (N : ℕ) : AOp → ℕ
  | .lit n => if n < shortLit then min n (max N (2 ^ 64)) / maxWord + 1 else 4 + 6 * (min n N / 2 ^ 64)
  | .reg _ => 4 + 6 * (N / 2 ^ 64)

/-- `a := a + x * y` for words -/
@[expose] public def mulAddWords (a : ℕ) (x y : DOp) (td : ℕ) : Code Empty Empty :=
  atom (.op .mul td x y) ;; atom (.aadd a (.reg td)) ;; atom (.op .mulh td x y) ;;
    whileNot (.zero td) (atom (.op .sub td (.reg td) (.lit 1)) ;; addBase a)

/-- `a := a + b * 2^64` -/
@[expose] public def addShifted (a : ℕ) (b : AOp) (ta : ℕ) : Code Empty Empty :=
  atom (.aset ta (.lit 0)) ;; whileNot (.eq (.reg ta) b) (atom (.aadd ta (.lit 1)) ;; addBase a)

/-- `a := a + b * c`: the product of the low words, then the high parts unit by unit -/
@[expose] public def mulAdd (a : ℕ) (b c : AOp) (td ta : ℕ) : Code Empty Empty :=
  atom (.aget td b) ;; atom (.aget (td + 1) c) ;; mulAddWords a (.reg td) (.reg (td + 1)) (td + 2) ;;
    atom (.aset ta (.reg td)) ;; timesHigh ta b (addShifted a c (ta + 1)) ;;
    atom (.aset ta (.reg (td + 1))) ;; atom (.aset (ta + 1) (.reg td)) ;;
    timesHigh ta c (addShifted a (.reg (ta + 1)) (ta + 2))

/-- How many times `k` is subtracted at once in a division by `k`. -/
@[expose] public def stride (k : ℕ) : ℕ := max 1 (maxWord / k)

/-- `a := b / k` for `k > 0`: subtract multiples of `k` near `2^64`, then divide words. Register `ta + 1` runs ahead of
the remainder in `ta` and is zero once the remainder is less than the multiple. -/
@[expose] public def div (a : ℕ) (b : AOp) (k td ta : ℕ) : Code Empty Empty :=
  let less r n := orInWords (.asub r) (sub r (.lit n) td (ta + 2)) (.lit n)
  atom (.acopy ta b) ;; atom (.aset a (.lit 0)) ;; atom (.acopy (ta + 1) b) ;; less (ta + 1) (k * stride k - 1) ;;
    whileNot (.eq (.reg (ta + 1)) (.lit 0)) (less (ta + 1) (k * stride k) ;; less ta (k * stride k) ;;
      atom (.aadd a (.lit (.ofNat _ (stride k))))) ;;
    if k < 2 ^ 64 then
      atom (.aget td (.reg ta)) ;; atom (.op .udiv td (.reg td) (.lit (.ofNat _ k))) ;; atom (.aadd a (.reg td))
    else skip

/-- The top word of `b` into `td`, and `x` times the number of words below it into `a` -/
@[expose] public def topWord (a : ℕ) (b : AOp) (x : Word) (td ta : ℕ) : Code Empty Empty :=
  let low := atom (.aget td (.reg ta)) ;; atom (.aset (ta + 1) (.reg td))
  atom (.acopy ta b) ;; atom (.aset a (.lit 0)) ;; low ;;
    whileNot (.eq (.reg (ta + 1)) (.reg ta)) (atom (.aset (ta + 2) (.lit 0)) ;;
      timesHigh (ta + 1) (.reg ta) (atom (.aadd (ta + 2) (.lit 1))) ;; atom (.acopy ta (.reg (ta + 2))) ;;
      atom (.aadd a (.lit x)) ;; low)

/-- `d := ⌊log₂ d⌋` -/
@[expose] public def logWord (d : ℕ) : Code Empty Empty :=
  atom (.op .or d (.reg d) (.lit 1)) ;; atom (.op .clz d (.reg d) (.reg d)) ;; atom (.op .sub d (.lit 63) (.reg d))

/-- `a := ⌊log₂ b⌋` -/
@[expose] public def log2 (a : ℕ) (b : AOp) (td ta : ℕ) : Code Empty Empty :=
  topWord a b 64 td ta ;; logWord td ;; atom (.aadd a (.reg td))

/-- `a := 2 ^ (⌊log₂ b⌋ + 1)`: the power of two above the top word, shifted up word by word -/
@[expose] public def nextPow2 (a : ℕ) (b : AOp) (td ta : ℕ) : Code Empty Empty :=
  topWord ta b 1 td (ta + 1) ;; logWord td ;; atom (.op .shl td (.lit 1) (.reg td)) ;; atom (.aset a (.reg td)) ;;
    atom (.aadd a (.reg td)) ;; whileNot (.eq (.reg ta) (.lit 0)) (atom (.asub ta (.lit 1)) ;;
      atom (.acopy (ta + 1) (.reg a)) ;; atom (.aset a (.lit 0)) ;; addShifted a (.reg (ta + 1)) (ta + 2))

end Macro

/-- A step of straight-line code: an instruction, or a routine on address registers. -/
public inductive Macro : Type where
  | atom (u : Atom)
  /-- `a := a + b` -/
  | addA (a : ℕ) (b : AOp) (td ta : ℕ)
  /-- `a := a - b`, stopping at 0 -/
  | subA (a : ℕ) (b : AOp) (td ta : ℕ)
  /-- `a := a + x * y` for words -/
  | mulAddD (a : ℕ) (x y : DOp) (td : ℕ)
  /-- `a := a + b * c` -/
  | mulAddA (a : ℕ) (b c : AOp) (td ta : ℕ)
  /-- `a := b / k` for `k > 0` -/
  | divA (a : ℕ) (b : AOp) (k td ta : ℕ)
  /-- `a := ⌊log₂ b⌋` -/
  | log2A (a : ℕ) (b : AOp) (td ta : ℕ)
  /-- `a := 2 ^ (⌊log₂ b⌋ + 1)` -/
  | nextPow2A (a : ℕ) (b : AOp) (td ta : ℕ)

by_recursor
/-- Its code. -/
@[expose] public def Macro.body : Macro → Code Empty Empty
  | atom u => .atom u
  | addA a b td ta => orInWords (.aadd a) (add a b td ta) b
  | subA a b td ta => orInWords (.asub a) (sub a b td ta) b
  | mulAddD a x y td => mulAddWords a x y td
  | mulAddA a b c td ta => mulAdd a b c td ta
  | divA a b k td ta => div a b k td ta
  | log2A a b td ta => log2 a b td ta
  | nextPow2A a b td ta => nextPow2 a b td ta

/-- Its code over any oracle names. -/
@[expose] public def Macro.code {Ω Ξ : Type} (m : Macro) : Code Ω Ξ := m.body.lift

/-- Its steps on address values at most `T` and operands of a routine at most `N`. -/
@[expose] public def Macro.cost (T N : ℕ) : Macro → ℕ
  | atom (.acopy ..) | atom (.ald ..) => 1 + awt T
  | atom _ => 1
  | addA _ b .. | subA _ b .. => addSteps (min T N) b
  | mulAddD .. => 4 + 5 * (min T N / 2 ^ 64)
  | mulAddA .. => 11 + 17 * (min T N / 2 ^ 64)
  | divA .. => 20 + 30 * (min T N / 2 ^ 64)
  | log2A .. => 9 + 15 * (min T N / 2 ^ 64)
  | nextPow2A .. => 12 + 27 * (min T N / 2 ^ 64)

/-- Straight-line code. -/
public abbrev Block : Type := List Macro

/-- `b`, then `c`. -/
@[expose] public def Block.andThen {Ω Ξ : Type} (b : Block) (c : Code Ω Ξ) : Code Ω Ξ :=
  b.foldr (fun m c => .seq m.code c) c

/-- Its code without oracle names. -/
@[expose] public def Block.body (b : Block) : Code Empty Empty := b.foldr (fun m c => .seq m.body c) .skip

/-- Its code. -/
public abbrev Block.code {Ω Ξ : Type} (b : Block) : Code Ω Ξ := b.andThen .skip

/-- Its steps on address values at most `T` and operands of routines at most `N`. -/
@[expose] public def Block.cost (b : Block) (T : ℕ) (N : ℕ := T) : ℕ := b.foldr (fun m n => m.cost T N + n) 0

@[simp] public theorem Block.subst_andThen {Ω Ξ Ω' Ξ' : Type} (σ : Ω → Replacement Ω' Ξ') (g : Ξ → Ξ') (b : Block)
    (c : Code Ω Ξ) : (b.andThen c).subst σ g = b.andThen (c.subst σ g) := by
  induction b with
  | nil => rfl
  | cons m b ih => exact congrArg₂ Code.seq (Code.subst_lift ..) ih

@[simp] public theorem Block.plug_andThen {Ω Ξ Ω' Ξ' : Type} [Fintype Ω'] [Fintype Ξ'] [DecidableEq Ω'] [DecidableEq Ξ']
    (s : Site Ω Ξ Ω' Ξ') (A : Prog Ω' Ξ') (b : Block) (c : Code (Ω ⊕ Fin 1) Ξ) :
    (b.andThen c).plug s A = b.andThen (c.plug s A) :=
  b.subst_andThen ..

public theorem Macro.avoids_body (m : Macro) (q h) : m.body.Avoids q h := by
  have words (u n) : (inWords u n).Avoids q h := by
    unfold inWords; induction n / maxWord <;> simp [Nat.repeat, *]
  cases m <;> simp only [body, orInWords, div] <;> (repeat' split) <;>
    simp [add, sub, timesHigh, addBase, mulAddWords, mulAdd, addShifted, log2, nextPow2, topWord, logWord, words]

@[simp] public theorem Block.avoids_andThen {Ω Ξ : Type} (b : Block) (c : Code Ω Ξ) (q h) {called} :
    (b.andThen c).Avoids q h called ↔ c.Avoids q h called := by
  induction b with
  | nil => rfl
  | cons m b ih => exact (and_iff_right (Code.avoids_lift.2 (m.avoids_body q _))).trans ih

end Crypto.Asm
