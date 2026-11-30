/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Quantum.Stream.Term.Unfolds
public import QL.Quantum.Registers.Ctx

/-! # Registers on cells, and steps that apply an operator inside a window of cells -/

public section

namespace QL

/-- How the basis states of a register lie on `w` work cells and `g` trash cells. -/
structure Lay (A : Type) : Type where
  w : ℕ
  g : ℕ
  work : A → ℕ → ℕ → Bool
  trash : A → ℕ → ℕ → Bool

namespace Lay

variable {A B C : Type}

/-- The bits of a cell that holds a tree. -/
@[expose] def code (v : BinaryTree) : ℕ → Bool := (v.prefixCode.getD · false)

/-- No cell. -/
@[expose] def unit : Lay Unit := ⟨0, 0, fun _ _ _ => false, fun _ _ _ => false⟩

/-- One work cell holds the encoding. -/
@[expose] def cell [Enc A] : Lay A := ⟨1, 0, fun a _ => code (enc a), fun _ _ _ => false⟩

/-- One trash cell holds the encoding. -/
@[expose] def junk [Enc A] : Lay A := ⟨0, 1, fun _ _ _ => false, fun a _ => code (enc a)⟩

/-- Side by side; on the trash the second lies on top. -/
@[expose] def prod (α : Lay A) (β : Lay B) : Lay (A × B) where
  w := α.w + β.w
  g := α.g + β.g
  work x k := if k < α.w then α.work x.1 k else β.work x.2 (k - α.w)
  trash x k := if k < α.g then α.trash x.1 k else β.trash x.2 (k - α.g)

/-- `n` blocks side by side. -/
@[expose] def pi (n : ℕ) (α : Lay A) : Lay (Fin n → A) where
  w := n * α.w
  g := n * α.g
  work x k := if h : k / α.w < n then α.work (x ⟨_, h⟩) (k % α.w) else fun _ => false
  trash x k := if h : k / α.g < n then α.trash (x ⟨_, h⟩) (k % α.g) else fun _ => false

/-- A cell, and then a block of `w` work cells and `g` trash cells that depends on it. -/
@[expose] def sigma [Enc C] {A : C → Type} (w g : ℕ) (α : ∀ c, Lay (A c)) : Lay (Σ c, A c) where
  w := w + 1
  g := g
  work x := fun | 0 => code (enc x.1) | k + 1 => if k < (α x.1).w then (α x.1).work x.2 k else fun _ => false
  trash x := (α x.1).trash x.2

/-- Another type on the same cells. -/
@[expose] def comap (α : Lay A) (f : B → A) : Lay B := ⟨α.w, α.g, fun b => α.work (f b), fun b => α.trash (f b)⟩

/-- The work cells are put on the trash. -/
@[expose] def dropped (α : Lay A) : Lay A :=
  ⟨0, α.g + α.w, fun _ _ _ => false, fun a k => if k < α.g then α.trash a k else α.work a (k - α.g)⟩

/-- `n` cells of `b` qubits on the trash. -/
@[expose] def raw (n b : ℕ) : Lay (Fin n → Bits b) :=
  ⟨0, n, fun _ _ _ => false, fun x k i => if h : k < n ∧ i < b then decide (x ⟨k, h.1⟩ ⟨i, h.2⟩ = 1) else false⟩

/-- The local tapes hold `T`, the cells hold `a`, and all other wires are blank. -/
@[expose] def seat (α : Lay A) (T : ℕ → BinaryTree) (a : A) : Site → Bool
  | ((.loc, t), i) => lay T ⟨t, i⟩
  | ((.work, c), i) => decide (c < α.w) && α.work a c i
  | ((.trash, c), i) => decide (c < α.g) && α.trash a c i

/-- `b` lies as `f b` does, but for blank work cells at the end. -/
structure Agree (β : Lay B) (α : Lay A) (f : B → A) : Prop where
  g : β.g = α.g
  work : ∀ b k i, (decide (k < β.w) && β.work b k i) = (decide (k < α.w) && α.work (f b) k i)
  trash : ∀ b, ∀ k < β.g, β.trash b k = α.trash (f b) k

/-- The cells determine the basis state. -/
@[expose] def Inj (α : Lay A) : Prop :=
  ∀ a a', (∀ k < α.w, α.work a k = α.work a' k) → (∀ k < α.g, α.trash a k = α.trash a' k) → a = a'

theorem Inj.seat {α : Lay A} (h : α.Inj) (T) : (α.seat T).Injective :=
  fun a a' e => h a a' (fun k hk => funext fun i => by simpa [Lay.seat, hk] using congrFun e ((.work, k), i))
    fun k hk => funext fun i => by simpa [Lay.seat, hk] using congrFun e ((.trash, k), i)

theorem Agree.seat_eq {α : Lay A} {β : Lay B} {f : B → A} (h : β.Agree α f) (T b) : β.seat T b = α.seat T (f b) := by
  funext ⟨⟨z, c⟩, i⟩
  have := h.work b c i
  have := h.trash b c
  have := h.g
  cases z <;> simp only [seat] <;> grind

@[simp] theorem seat_comap (α : Lay A) (f : B → A) (T b) : (α.comap f).seat T b = α.seat T (f b) := rfl

end Lay

section
variable [Extra] [so : Sockets]

/-- Where the steps work: in a window of `e` cells, from `w` work cells and `g` trash cells to `w'` and `g'`. -/
structure LBox (l : List Ins) (e : ℕ) (S : ℕ∞) (w g w' g' : ℕ) : Prop where
  src : w ≤ e
  tgt : w' ≤ e
  keeps : Ins.Keeps e l g
  last : Ins.last l g = g'
  forward : Ins.Forward S l g

/-- With the input `x`, the steps `l` apply `U` inside a window of `e` cells. -/
structure LImpl {A B : Type} [Fintype B] (l : List Ins) (x : BinaryTree) (e : ℕ) (S : ℕ∞) (α : Lay A) (β : Lay B)
    (U : Matrix B A ℂ) : Prop extends box : LBox l e S α.w α.g β.w β.g where
  act : ∀ a, Ins.run l α.g (.ket (α.seat (tapes [x]) a)) = ∑ b, U b a • .ket (β.seat (tapes [x]) b)

end

/-- The context is `Ok`, and the parameters are short. -/
structure QCtx.Fine (Q : QCtx) : Prop where
  ok : Q.Ok
  short : PBd Q.par fun i => (Q.par.inp i).size

namespace QCtx.Fine

variable {Q : QCtx}

theorem of {Γ : Ctx} (h : PolyU Γ Γ.sz) (h' : PBd Γ fun i => (Γ.inp i).size) : (QCtx.of Γ).Fine := ⟨.of h h', h'⟩
theorem ext (h : Q.Fine) {α : Q.all.ι → Type} [∀ j, Enc (α j)] {P : ∀ j, α j → Prop} (hα : Small Q.all α P) :
    (Q.ext α P).Fine := ⟨h.ok.ext hα, h.short⟩
theorem extPar (h : Q.Fine) (α : Q.par.ι → Type) [∀ i, Enc (α i)] (P : ∀ i, α i → Prop) : (Q.extPar α P).Fine :=
  ⟨h.ok.extPar α P, h.short.weaken.add .var⟩
theorem round (h : Q.Fine) (n : Q.par.ι → ℕ) : (Q.round n).Fine := h.extPar ..

end QCtx.Fine

end QL
