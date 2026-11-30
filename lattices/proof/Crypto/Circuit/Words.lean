/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Basis
public import Crypto.Circuit.Oblivious
import Crypto.Util.ByRecursor

/-! # Words on wires -/

namespace Crypto.Lang

variable {α : Type} {R : Ctx} {Q : List Shape} {s t : Shape} {k : Kind} {n : ℕ}

/-- The wires of a word. -/
public abbrev Shape.qword : Shape := .bits wordBits

namespace Shape

by_recursor
/-- The wires that hold words laid out as `s`. -/
@[expose, simp, implicit_reducible] public def wires : Shape → Shape
  | one => qword
  | vec n s => vec n s.wires
  | prod s t => prod s.wires t.wires

@[simp] public theorem size_wires (s : Shape) : s.wires.size = s.size * wordBits := by
  induction s <;> simp [Nat.add_mul, Nat.mul_assoc, *]

public theorem wires_ne_one (s : Shape) : s.wires ≠ one := by cases s <;> simp

/-- Values on wires as values whose cells are the bits of a word. -/
@[expose] public def byWord : (s : Shape) → s.wires.Val α ≃ s.Val (Fin wordBits → α)
  | one => .refl _
  | vec _ s => .piCongrRight fun _ => s.byWord
  | prod s t => s.byWord.prodCongr t.byWord

theorem byWord_read (f : ℕ → α) (a b : ℕ) :
    s.byWord (s.wires.read f (a + b * wordBits)) = s.read (fun i (j : Fin wordBits) => f (a + i * wordBits + j)) b := by
  induction s generalizing b with
  | one => funext j; simp [byWord]
  | vec n s ih => exact funext fun i => (congrArg (fun p => s.byWord (s.wires.read f p)) (by simp; ring)).trans (ih _)
  | prod s t ih ih' =>
    exact Prod.ext (ih _) ((congrArg (fun p => t.byWord (t.wires.read f p)) (by simp; ring)).trans (ih' _))

/-- The same view of the wires. -/
@[expose, simps] public def Iso.wires (e : s.Iso t) : s.wires.Iso t.wires where
  hom x := t.byWord.symm (e.hom (s.byWord x))
  inv x := s.byWord.symm (e.inv (t.byWord x))
  size_eq := by simp [e.size_eq]
  hom_read f a := by
    rw [Equiv.symm_apply_eq, ← Nat.add_zero a, ← Nat.zero_mul wordBits, byWord_read, byWord_read, e.hom_read]
  inv_read f a := by
    rw [Equiv.symm_apply_eq, ← Nat.add_zero a, ← Nat.zero_mul wordBits, byWord_read, byWord_read, e.inv_read]
  one_iff := by simp [wires_ne_one]

/-- The bits of the words. -/
@[expose, simp] public def enc : (s : Shape) → s.Val Word → s.wires.Val Bool
  | one, x => ofBV wordBits x
  | vec _ s, x => fun i => s.enc (x i)
  | prod s t, x => (s.enc x.1, t.enc x.2)

theorem byWord_enc_read (f : ℕ → Word) (a : ℕ) :
    s.byWord (s.enc (s.read f a)) = s.read (fun i => ofBV wordBits (f i)) a := by
  induction s generalizing a with
  | one => rfl
  | vec n s ih => exact funext fun _ => ih _
  | prod s t ih ih' => exact Prod.ext (ih _) (ih' _)

@[simp] public theorem Iso.wires_hom_enc (e : s.Iso t) (x : s.Val Word) :
    t.byWord.symm (e.hom (s.byWord (s.enc x))) = t.enc (e.hom x) := by
  rw [← read_flat (d := 0) x, byWord_enc_read, e.hom_read, e.hom_read, Equiv.symm_apply_eq, byWord_enc_read]

@[simp] public theorem enc_zero : s.enc (s.const 0) = s.wires.zero := by
  induction s with
  | one => funext j; simp
  | vec _ _ ih => exact funext fun _ => ih
  | prod _ _ ih ih' => exact Prod.ext ih ih'

public theorem enc_surjective : Function.Surjective s.enc := by
  induction s with
  | one => exact fun x => ⟨toBV x, ofBV_toBV x⟩
  | vec _ _ ih => exact fun x => ⟨fun i => (ih (x i)).choose, funext fun i => (ih (x i)).choose_spec⟩
  | prod _ _ ih ih' => exact ih.prodMap ih'

end Shape

by_recursor
/-- The wires that hold a variable. -/
@[expose, simp, implicit_reducible] public def Kind.wires : Kind → Shape
  | data s => s.wires
  | idx _ | nat _ => .bits 0

/-- The bits of a value. -/
@[expose] public def Kind.enc : (k : Kind) → k.Val → k.wires.Val Bool
  | data s, x => s.enc x
  | idx _, _ | nat _, _ => nofun

@[simp] public theorem Kind.enc_data (x : s.Val Word) : (data s).enc x = s.enc x := rfl

@[simp] public theorem Kind.size_wires (h : k.Wired) : k.wires.size = k.size * wordBits := by
  cases k <;> first | exact h.elim | simp

/-- Bitwise word expressions over classical variables and wires. -/
public inductive QExp (R : Ctx) (Q : List Shape) : Type 1 where
  | cl (e : WExp R [])
  | wire (p : Wires R [] Q .qword)
  | op (f : Bitwise) (x y : QExp R Q)

/-- The value. -/
@[expose, simp] public def QExp.eval (r : R.Val) (q : Basis Q) : QExp R Q → Word
  | cl e => e.eval r .nil
  | wire p => toBV (p.get r .nil q)
  | op f x y => f.op.eval (x.eval r q) (y.eval r q)

end Crypto.Lang
