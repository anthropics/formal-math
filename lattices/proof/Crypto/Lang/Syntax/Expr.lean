/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Syntax.Size
import Crypto.Util.ByRecursor

/-! # Places and expressions -/

namespace Crypto.Lang

variable {R W Γ : Ctx} {α : Type}

/-- The size of the entries of a vector; `small`: offsets are computed on words. -/
public structure Stride (R W : Ctx) (n : ℕ) (s : Shape) : Type where
  z : Sz R W s.size
  small : Bool := false
  fits : small → n * s.size < 2 ^ 64 := by simp

/-- The stride of a vector of single cells. -/
@[expose] public def Stride.one {n : ℕ} : Stride R W n .one := { z := Sz.lit Shape.one.size }

/-! ## Places -/

/-- A part of shape `t` within a value of shape `s`. -/
public inductive Step (R W : Ctx) : Shape → Shape → Type 1 where
  | fst {a b : Shape} : Step R W (.prod a b) a
  | snd {a b : Shape} (z : Sz R W a.size) : Step R W (.prod a b) b
  | elem {n : ℕ} {s : Shape} (i : Idx R W n) (z : Stride R W n s) : Step R W (.vec n s) s
  | slice {n : ℕ} {s : Shape} (l : ℕ) (o : Num R W (· + l ≤ n)) (z : Stride R W n s) : Step R W (.vec n s) (.vec l s)
  | iso {s t : Shape} (e : s.Iso t) : Step R W s t
  /-- the whole, with a way to compute its size -/
  | sized {s : Shape} (z : Sz R W s.size) : Step R W s s

by_recursor
/-- The part. -/
@[expose, simp] public def Step.get (r : R.Val) (w : W.Val) : {s t : Shape} → Step R W s t → s.Val α → t.Val α
  | _, _, fst, x => x.1
  | _, _, snd _, x => x.2
  | _, _, elem i _, x => x (i.val r w)
  | _, _, slice l o _, x => Lang.slice (o.e.eval r w) l (o.ok r w).2 x
  | _, _, iso e, x => e.hom x
  | _, _, sized _, x => x

by_recursor
/-- The whole with the part replaced. -/
@[expose, simp] public def Step.put (r : R.Val) (w : W.Val) :
    {s t : Shape} → Step R W s t → s.Val α → t.Val α → s.Val α
  | _, _, fst, x, y => (y, x.2)
  | _, _, snd _, x, y => (x.1, y)
  | _, _, elem i _, x, y => Function.update x (i.val r w) y
  | _, _, slice _ o _, x, y => splice (o.e.eval r w) x y
  | _, _, iso e, _, y => e.inv y
  | _, _, sized _, _, y => y

by_recursor
/-- The first cell of the part, counted from the first cell of the whole. -/
@[expose, simp] public def Step.offset (r : R.Val) (w : W.Val) : {s t : Shape} → Step R W s t → ℕ
  | _, _, fst | _, _, iso _ | _, _, sized _ => 0
  | .prod a _, _, snd _ => a.size
  | _, s, elem i _ => i.e.eval r w * s.size
  | .vec _ s, _, slice _ o _ => o.e.eval r w * s.size

/-- The way from a value of kind `k₀` to a part of it; its indices read `R` and `W`. -/
public inductive Path (R W : Ctx) (k₀ : Kind) : Kind → Type 1 where
  | nil : Path R W k₀ k₀
  | snoc {s t : Shape} (p : Path R W k₀ (.data s)) (st : Step R W s t) : Path R W k₀ (.data t)

namespace Path

variable {k₀ k₁ : Kind} (r : R.Val) (w : W.Val)

by_recursor
/-- The part. -/
@[expose, simp] public def get : {k : Kind} → Path R W k₀ k → k₀.ValOf α → k.ValOf α
  | _, nil, x => x
  | _, snoc p st, x => st.get r w (p.get x)
termination_by structural _ p => p

by_recursor
/-- The whole with the part replaced. -/
@[expose, simp] public def put : {k : Kind} → Path R W k₀ k → k₀.ValOf α → k.ValOf α → k₀.ValOf α
  | _, nil, _, y => y
  | _, snoc p st, x, y => p.put x (st.put r w (p.get r w x) y)
termination_by structural _ p => p

by_recursor
/-- The first cell of the part, counted from the first cell of the whole. -/
@[expose, simp] public def offset : {k : Kind} → Path R W k₀ k → ℕ
  | _, nil => 0
  | _, snoc p st => p.offset + st.offset r w
termination_by structural _ p => p

by_recursor
/-- First `q`, then the path. -/
@[expose, simp] public def after : {k : Kind} → Path R W k₀ k → (q : Path R W k₁ k₀) → Path R W k₁ k
  | _, nil, q => q
  | _, snoc p st, q => snoc (p.after q) st
termination_by structural _ p => p

end Path

/-- A variable of `Γ` or a part of one. -/
public structure Place (R W Γ : Ctx) (k : Kind) : Type 1 where
  {kind : Kind}
  v : Var Γ kind
  path : Path R W kind k

namespace Place

variable {k : Kind} {s t : Shape}

/-- The whole variable. -/
public abbrev var (v : Var Γ k) : Place R W Γ k := ⟨v, .nil⟩

/-- A part of the place. -/
public abbrev sub (p : Place R W Γ (.data s)) (st : Step R W s t) : Place R W Γ (.data t) := ⟨p.v, p.path.snoc st⟩

by_recursor
/-- Its value in `g`, the indices being evaluated at `r`, `w`. -/
@[expose, simp] public def get (r : R.Val) (w : W.Val) (g : Γ.Val) {k : Kind} : Place R W Γ k → k.Val
  | ⟨v, p⟩ => p.get r w (v.get g)

by_recursor
/-- `g` with the place set, the indices being evaluated at `r`, `w`. -/
@[expose, simp] public def put (r : R.Val) (w : W.Val) (g : Γ.Val) : Place R W Γ k → k.Val → Γ.Val
  | ⟨v, p⟩, x => v.set g (p.put r w (v.get g) x)

variable (p : Place R W Γ k) (r : R.Val) (w : W.Val) (g : Γ.Val)

@[simp] public theorem path_get : p.path.get r w (p.v.get g) = p.get r w g := rfl

@[simp] public theorem path_put (x : k.Val) : p.v.set g (p.path.put r w (p.v.get g) x) = p.put r w g x := rfl

end Place

/-- What can be read in place: a place of either context, or a literal. -/
public inductive Src (R W : Ctx) : Kind → Type 1 where
  | r {k : Kind} (p : Place R W R k) : Src R W k
  | w {k : Kind} (p : Place R W W k) : Src R W k
  | word (c : Word) : Src R W .word
  | idx {m : ℕ} (i : Fin m) : Src R W (.idx m)
  | nat (k : ℕ) : Src R W (.nat k)

by_recursor
/-- Its value in `r`, `w`, the indices being evaluated at `r`, `w₀`. -/
@[expose, simp] public def Src.get (r : R.Val) (w₀ w : W.Val) : {k : Kind} → Src R W k → k.Val
  | _, .r p => p.get r w₀ r
  | _, .w p => p.get r w₀ w
  | _, word c => c
  | _, idx i => i
  | _, nat _ => ()

/-- The number of qubits of a context of wires. -/
@[expose, simp, implicit_reducible] public def numQubits : List Shape → ℕ
  | [] => 0
  | s :: Q => s.size + numQubits Q

by_recursor
/-- The first qubit of a variable, the wires being numbered in the order of the context. -/
@[expose, simp] public def Var.first : {Q : List Shape} → {s : Shape} → Var Q s → ℕ
  | _, _, z => 0
  | t :: _, _, s v => t.size + v.first

/-- A variable of the wires `Q` or a part of one. -/
public structure Wires (R W : Ctx) (Q : List Shape) (s : Shape) : Type 1 where
  {shape : Shape}
  v : Var Q shape
  path : Path R W (.data shape) (.data s)

section
variable {Q : List Shape} {s t : Shape}

public theorem Var.ne_nil (v : Var Q s) : Q ≠ [] := by cases v <;> nofun

/-- The whole variable. -/
public abbrev Wires.var (v : Var Q s) : Wires R W Q s := ⟨v, .nil⟩

/-- A part of the wires. -/
public abbrev Wires.sub (q : Wires R W Q s) (st : Step R W s t) : Wires R W Q t := ⟨q.v, q.path.snoc st⟩

by_recursor
/-- Its first qubit. -/
@[expose, simp] public def Wires.first (r : R.Val) (w : W.Val) : Wires R W Q s → ℕ
  | ⟨v, p⟩ => v.first + p.offset r w

end

/-! ## Words, values, conditions -/

/-- Word expressions. -/
public inductive WExp (R W : Ctx) : Type 1 where
  | get (p : Src R W .word)
  /-- the low word of a natural -/
  | ix (e : AnyNum R W)
  | op (f : Op) (x y : WExp R W)

/-- A literal. -/
public abbrev WExp.lit (c : Word) : WExp R W := .get (.word c)

by_recursor
/-- The value. -/
@[expose, simp] public def WExp.eval (r : R.Val) (w : W.Val) : WExp R W → Word
  | get p => p.get r w w
  | ix e => .ofNat _ (e.e.eval r w)
  | op f x y => f.eval (x.eval r w) (y.eval r w)

/-- What a variable can be given. -/
public inductive Exp (R W : Ctx) : Kind → Type 1 where
  | word (e : WExp R W) : Exp R W .word
  /-- a variable declared with `small` is kept in a data register -/
  | idx {m : ℕ} (i : Idx R W m) (small : Bool := false) (fits : small → m ≤ 2 ^ 64 := by simp) : Exp R W (.idx m)
  | nat {k : ℕ} (z : Sz R W k) : Exp R W (.nat k)
  /-- zero in every cell; a variable so declared is a buffer in memory -/
  | zero (s : Shape) (z : Sz R W s.size) : Exp R W (.data s)

by_recursor
/-- The value. -/
@[expose, simp] public def Exp.eval (r : R.Val) (w : W.Val) : {k : Kind} → Exp R W k → k.Val
  | _, word e => e.eval r w
  | _, idx i _ _ => i.val r w
  | _, nat _ => ()
  | _, zero s _ => s.const (0 : Word)

/-- Conditions. -/
public inductive Cond (R W : Ctx) : Type 1 where
  | zero (e : WExp R W)
  | eq (x y : AnyNum R W)
  | lt (x y : AnyNum R W)
  | not (c : Cond R W)

by_recursor
/-- Whether it holds. -/
@[expose, simp] public def Cond.eval (r : R.Val) (w : W.Val) : Cond R W → Bool
  | zero e => decide (e.eval r w = 0)
  | eq x y => decide (x.e.eval r w = y.e.eval r w)
  | lt x y => decide (x.e.eval r w < y.e.eval r w)
  | not c => !c.eval r w

end Crypto.Lang
