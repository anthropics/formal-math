/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Lang.Syntax.Index
public import Crypto.Words.LenExpr
import Crypto.Util.ByRecursor

/-! # Substitution in naturals; sizes -/

namespace Crypto.Lang

variable {R W R' W' R₁ W₁ R₂ W₂ : Ctx} {k : Kind} {n : ℕ}

/-- A variable as a number. -/
@[expose, simp] public def Ref.leaf : {k : Kind} → Ref R W k → Ix R W
  | .idx _, x => .idx x
  | .nat _, x => .nat x
  | .data .one, x => .word x
  | .data (.vec ..), _ | .data (.prod ..), _ => .lit 0

public theorem Ref.wf_leaf (x : Ref R W k) (r w) : x.leaf.WF r w := by
  rcases k with (_ | _ | _) | _ | _ <;> trivial

public theorem Ref.eval_leaf {x : Ref R W k} {y : Ref R' W' k} {r w r' w'} (h : x.get r w = y.get r' w') :
    x.leaf.eval r w = y.leaf.eval r' w' := by
  rcases k with (_ | _ | _) | _ | _ <;> simp [h, -Ref.get]

namespace Ix

by_recursor
/-- Replace each variable by an expression. -/
@[expose, simp] public def bind (f : ∀ {k}, Ref R W k → Ix R' W') : Ix R W → Ix R' W'
  | lit n => lit n
  | idx x | nat x | word x => f x
  | add x y => add (x.bind f) (y.bind f)
  | mul x y => mul (x.bind f) (y.bind f)
  | sub x y => sub (x.bind f) (y.bind f)
  | div x y => div (x.bind f) (y.bind f)
  | mod x y => mod (x.bind f) (y.bind f)
  | diff x y => diff (x.bind f) (y.bind f)
  | small x => small (x.bind f)
  | len e x => len e (x.bind f)

/-- Every variable satisfies `P`. -/
@[expose, simp] public def All (P : ∀ {k}, Ref R W k → Prop) : Ix R W → Prop
  | lit _ => True
  | idx x | nat x | word x => P x
  | add x y | mul x y | sub x y | div x y | mod x y | diff x y => x.All P ∧ y.All P
  | small x | len _ x => x.All P

public theorem All.mono {P P' : ∀ {k}, Ref R W k → Prop} {e : Ix R W} (h : e.All P)
    (hP : ∀ k (x : Ref R W k), P x → P' x) : e.All P' := by
  induction e with
  | lit => trivial
  | idx | nat | word => exact hP _ _ h
  | small _ ih | len _ _ ih => exact ih h
  | _ => rename_i ih ih'; exact h.imp ih ih'

@[simp] theorem bind_leaf (e : Ix R W) : e.bind Ref.leaf = e := by induction e <;> simp [*]

theorem bind_bind (e : Ix R W) (f : ∀ {k}, Ref R W k → Ix R₁ W₁) (g : ∀ {k}, Ref R₁ W₁ k → Ix R₂ W₂) :
    (e.bind f).bind g = e.bind fun x => (f x).bind g := by
  induction e <;> simp [*]

theorem all_bind {P : ∀ {k}, Ref R' W' k → Prop} {e : Ix R W} {f : ∀ {k}, Ref R W k → Ix R' W'} :
    (e.bind f).All P ↔ e.All fun x => (f x).All P := by
  induction e <;> simp [*]

theorem bind_congr {e : Ix R W} {f : ∀ {k}, Ref R W k → Ix R₁ W₁} {g : ∀ {k}, Ref R W k → Ix R₂ W₂} {r₁ w₁ r₂ w₂}
    (h : e.All fun x => (f x).WF r₁ w₁ ∧ (f x).eval r₁ w₁ = (g x).eval r₂ w₂) :
    (e.bind f).eval r₁ w₁ = (e.bind g).eval r₂ w₂ ∧ ((e.bind g).WF r₂ w₂ → (e.bind f).WF r₁ w₁) := by
  induction e with
  | lit => exact ⟨rfl, id⟩
  | idx | nat | word => exact ⟨h.2, fun _ => h.1⟩
  | small _ ih | len _ _ ih => simp +contextual only [bind, eval, WF, ih h, true_and, implies_true]
  | _ => rename_i ih ih'; simp +contextual only [bind, eval, WF, ih h.1, ih' h.2, true_and, implies_true]

public theorem bind_spec {e : Ix R W} {f : ∀ {k}, Ref R W k → Ix R' W'} {r w r' w'}
    (h : e.All fun x => (f x).WF r' w' ∧ (f x).eval r' w' = x.leaf.eval r w) :
    (e.bind f).eval r' w' = e.eval r w ∧ (e.WF r w → (e.bind f).WF r' w') := by
  simpa using bind_congr (g := Ref.leaf) h

/-- The value of a size. -/
@[expose, simp] public def sizeLit : Kind → Ix [] []
  | .nat n => lit n
  | .data _ | .idx _ => lit 0

/-- The expression with each size replaced by its value. -/
@[expose, simp] public def close (e : Ix R W) : Ix [] [] := e.bind fun {k} _ => sizeLit k

/-- It reads sizes only, and its value is `n`. -/
@[expose, simp] public def IsSize (e : Ix R W) (n : ℕ) : Prop :=
  (e.All fun {k} _ => ∃ m, k = .nat m) ∧ e.close.WF (R := []) (W := []) () () ∧
    e.close.eval (R := []) (W := []) () () = n

public theorem IsSize.bind {e : Ix R W} (h : e.IsSize n) {f : ∀ {k}, Ref R W k → Ix R' W'}
    (hf : ∀ m (x : Ref R W (.nat m)), (f x).IsSize m) : (e.bind f).IsSize n := by
  have := bind_congr (e := e) (R₁ := []) (W₁ := []) (R₂ := []) (W₂ := []) (f := fun x => (f x).close)
    (g := fun {k} _ => sizeLit k) (r₁ := ()) (w₁ := ()) (r₂ := ()) (w₂ := ())
    (h.1.mono (by rintro _ x ⟨m, rfl⟩; exact (hf m x).2))
  refine ⟨all_bind.2 (h.1.mono ?_), ?_, ?_⟩
  · rintro _ x ⟨m, rfl⟩; exact (hf m x).1
  · rw [close, bind_bind]; exact this.2 h.2.1
  · rw [close, bind_bind]; exact this.1.trans h.2.2

public theorem IsSize.ok {e : Ix R W} (h : e.IsSize n) (r w) : e.WF r w ∧ e.eval r w = n := by
  have := bind_congr (e := e) (f := Ref.leaf) (g := fun {k} _ => sizeLit k) (R₂ := []) (W₂ := [])
    (r₁ := r) (w₁ := w) (r₂ := ()) (w₂ := ()) (h.1.mono (by rintro _ x ⟨m, rfl⟩; exact ⟨trivial, rfl⟩))
  rw [bind_leaf] at this
  exact ⟨this.2 h.2.1, this.1.trans h.2.2⟩

end Ix

/-- A way to compute the size `n` from the sizes in scope. -/
public structure Sz (R W : Ctx) (n : ℕ) : Type where
  e : Ix R W
  isSize : e.IsSize n

namespace Sz

variable {a b : ℕ}

public theorem ok (z : Sz R W n) (r : R.Val) (w : W.Val) : z.e.WF r w ∧ z.e.eval r w = n := z.isSize.ok r w

/-- A literal. -/
public abbrev lit (n : ℕ) : Sz R W n := ⟨.lit n, trivial, trivial, rfl⟩

/-- A variable. -/
public abbrev var (v : Var R (.nat n)) : Sz R W n := ⟨.nat (.r v), ⟨n, rfl⟩, trivial, rfl⟩

/-- A sum. -/
public abbrev add (x : Sz R W a) (y : Sz R W b) : Sz R W (a + b) :=
  ⟨.add x.e y.e, ⟨x.2.1, y.2.1⟩, ⟨x.2.2.1, y.2.2.1⟩, congrArg₂ (· + ·) x.2.2.2 y.2.2.2⟩

/-- A product. -/
public abbrev mul (x : Sz R W a) (y : Sz R W b) : Sz R W (a * b) :=
  ⟨.mul x.e y.e, ⟨x.2.1, y.2.1⟩, ⟨x.2.2.1, y.2.2.1⟩, congrArg₂ (· * ·) x.2.2.2 y.2.2.2⟩

/-- The number of words that hold so many bits. -/
public abbrev words (x : Sz R W a) : Sz R W (words a) :=
  ⟨.len LenExpr.var.words x.e, x.2.1, x.2.2.1, congrArg Crypto.words x.2.2.2⟩

/-- At an equal size. -/
@[expose] public def cast (x : Sz R W a) (h : a = b) : Sz R W b := ⟨x.e, h ▸ x.2⟩

/-- The size of a vector of single cells. -/
@[expose] public def cells (x : Sz R W n) : Sz R W (Shape.vec n .one).size := x.cast (Nat.mul_one n).symm

/-- In another context, given the sizes there. -/
@[expose] public def bind (z : Sz R W n) (f : ∀ {m}, Ref R W (.nat m) → Sz R' W' m) : Sz R' W' n :=
  ⟨z.e.bind fun {k} x => match k, x with | .nat _, x => (f x).e | _, _ => .lit 0, z.2.bind fun _ x => (f x).2⟩

end Sz

end Crypto.Lang
