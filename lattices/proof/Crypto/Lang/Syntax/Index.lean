/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Syntax.Shape
import Crypto.Util.ByRecursor
public import CryptoDefs.Foundations

/-! # Variables and naturals

Expressions read two contexts: `R` (read-only) and `W` (writable). Where a variable is kept (a register of either
file, memory, or a literal known to the compiler) is not part of its kind. -/

namespace Crypto.Lang

universe u

/-- What a variable holds. -/
public inductive Kind : Type where
  /-- words in the layout `s` -/
  | data (s : Shape)
  /-- a natural below `m` -/
  | idx (m : ℕ)
  /-- the natural `k`: a size available at run time -/
  | nat (k : ℕ)

/-- One word. -/
public abbrev Kind.word : Kind := .data .one

/-- A vector of words. -/
public abbrev Kind.vec (n : ℕ) : Kind := .data (.vec n .one)

/-- A string of `m` bits in words. -/
public abbrev Kind.bits (m : ℕ) : Kind := .vec (words m)

/-- The values of a kind, the cells of data holding `α`. -/
@[expose, implicit_reducible] public def Kind.ValOf (α : Type) : Kind → Type
  | data s => s.Val α
  | idx m => Fin m
  | nat _ => Unit

/-- The values of a kind. -/
public abbrev Kind.Val : Kind → Type := ValOf Word

/-- The number of registers or memory cells. -/
@[expose, simp, implicit_reducible] public def Kind.size : Kind → ℕ
  | data s => s.size
  | _ => 1

/-- A context: the kinds of its variables, the innermost first. -/
public abbrev Ctx : Type := List Kind

/-- A value of `V k` for each entry `k` of a list, as nested pairs. -/
@[expose, implicit_reducible] public def Tuple {κ : Type} (V : κ → Type) : List κ → Type
  | [] => Unit
  | k :: Γ => V k × Tuple V Γ

/-- The values of a context. -/
public abbrev Ctx.Val : Ctx → Type := Tuple Kind.Val

/-- The value of the empty context. -/
public abbrev Ctx.Val.nil : Ctx.Val [] := ()

/-- A position of a list holding `k`. -/
public inductive Var {κ : Type} : List κ → κ → Type where
  | z {Γ : List κ} {k : κ} : Var (k :: Γ) k
  | s {Γ : List κ} {k k' : κ} : Var Γ k → Var (k' :: Γ) k

by_recursor eager
/-- The position as a number. -/
@[expose, simp] public def Var.ix {κ : Type} : {Γ : List κ} → {k : κ} → Var Γ k → ℕ
  | _, _, z => 0
  | _, _, s v => v.ix + 1

by_recursor
/-- The variable's value. -/
@[expose, simp, implicit_reducible] public def Var.get {κ : Type} {V : κ → Type} :
    {Γ : List κ} → {k : κ} → Var Γ k → Tuple V Γ → V k
  | _, _, z, g => g.1
  | _, _, s v, g => v.get g.2

by_recursor
/-- The context's value with the variable set. -/
@[expose, simp] public def Var.set {κ : Type} {V : κ → Type} :
    {Γ : List κ} → {k : κ} → Var Γ k → Tuple V Γ → V k → Tuple V Γ
  | _, _, z, g, x => (x, g.2)
  | _, _, s v, g, x => (g.1, v.set g.2 x)

/-- One `A k` for each entry `k` of a list. -/
public inductive Args {κ : Type} (A : κ → Type u) : List κ → Type u where
  | nil : Args A []
  | cons {k : κ} {Γ : List κ} : A k → Args A Γ → Args A (k :: Γ)

by_recursor
/-- Apply a function to each entry. -/
@[expose, simp] public def Args.map {κ : Type} {A B : κ → Type u} (f : ∀ {k}, A k → B k) :
    {Γ : List κ} → Args A Γ → Args B Γ
  | _, nil => nil
  | _, cons a σ => cons (f a) (σ.map f)

by_recursor eager
/-- The list of the entries' images. -/
@[expose, simp] public def Args.toList {κ β : Type} {A : κ → Type u} (f : ∀ {k}, A k → β) :
    {Γ : List κ} → Args A Γ → List β
  | _, nil => []
  | _, cons a σ => f a :: σ.toList f

by_recursor
/-- The value of a context from a value for each entry. -/
@[expose, simp] public def Args.val {κ : Type} {A : κ → Type u} {V : κ → Type} (f : ∀ {k}, A k → V k) :
    {Γ : List κ} → Args A Γ → Tuple V Γ
  | _, nil => ()
  | _, cons a σ => (f a, σ.val f)

variable {R W : Ctx}

/-- A variable of either context. -/
public inductive Ref (R W : Ctx) (k : Kind) : Type where
  | r (v : Var R k)
  | w (v : Var W k)

by_recursor
/-- Its value. -/
@[expose, simp, implicit_reducible] public def Ref.get {k : Kind} (r : R.Val) (w : W.Val) : Ref R W k → k.Val
  | .r v => v.get r
  | .w v => v.get w

/-! ## Naturals -/

/-- Naturals; `div`, `mod`, `diff` and `small` are computed on words, which `WF` justifies. -/
public inductive Ix (R W : Ctx) : Type where
  | lit (n : ℕ)
  | idx {m : ℕ} (x : Ref R W (.idx m))
  | nat {k : ℕ} (x : Ref R W (.nat k))
  | word (x : Ref R W .word)
  | add (x y : Ix R W)
  | mul (x y : Ix R W)
  /-- truncated subtraction -/
  | sub (x y : Ix R W)
  | div (x y : Ix R W)
  | mod (x y : Ix R W)
  /-- subtraction of a smaller number -/
  | diff (x y : Ix R W)
  /-- the same value, known to fit a word -/
  | small (x : Ix R W)
  /-- a length expression at the level `x` -/
  | len (e : LenExpr) (x : Ix R W)

by_recursor
/-- The value. -/
@[expose, simp, implicit_reducible] public def Ix.eval (r : R.Val) (w : W.Val) : Ix R W → ℕ
  | lit n => n
  | idx x => (x.get r w).1
  | nat (k := k) _ => k
  | word x => (x.get r w).toNat
  | add x y => x.eval r w + y.eval r w
  | mul x y => x.eval r w * y.eval r w
  | sub x y | diff x y => x.eval r w - y.eval r w
  | div x y => x.eval r w / y.eval r w
  | mod x y => x.eval r w % y.eval r w
  | small x => x.eval r w
  | len e x => e.eval (x.eval r w)

/-- The operations computed on words are exact. -/
@[expose, simp] public def Ix.WF (r : R.Val) (w : W.Val) : Ix R W → Prop
  | add x y | mul x y | sub x y => x.WF r w ∧ y.WF r w
  | div x y | mod x y => x.WF r w ∧ y.WF r w ∧ x.eval r w < 2 ^ 64 ∧ y.eval r w < 2 ^ 64
  | diff x y => x.WF r w ∧ y.WF r w ∧ y.eval r w ≤ x.eval r w ∧ x.eval r w - y.eval r w < 2 ^ 64
  | small x => x.WF r w ∧ x.eval r w < 2 ^ 64
  | len _ x => x.WF r w
  | _ => True

/-- An expression whose value always satisfies `P`. -/
public structure Num (R W : Ctx) (P : ℕ → Prop) : Type where
  e : Ix R W
  ok : ∀ r w, e.WF r w ∧ P (e.eval r w)

/-- An index below `m`. -/
public abbrev Idx (R W : Ctx) (m : ℕ) : Type := Num R W (· < m)

/-- A natural with no bound. -/
public abbrev AnyNum (R W : Ctx) : Type := Num R W fun _ => True

/-- An index's value. -/
@[expose, simp] public def Idx.val {m : ℕ} (i : Idx R W m) (r : R.Val) (w : W.Val) : Fin m :=
  ⟨i.e.eval r w, (i.ok r w).2⟩

/-- A literal. -/
public abbrev Num.lit {P : ℕ → Prop} (n : ℕ) (h : P n) : Num R W P := ⟨.lit n, fun _ _ => ⟨trivial, h⟩⟩

end Crypto.Lang
