/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Size.List
public import QL.Poly.Bound.Subst
public import QL.Witness.Basic

/-! # Contexts

A context is a family of situations: what a program is given in each, and the sizes in which bounds are polynomial. -/

public section

namespace QL

open QL.BinaryTree

/-- The parts of which a size is the sum; bounds are monomials in them. -/
class Parts {ι : Type} (sz : ι → ℕ) : Type where
  vars : ι → List ℕ
  sum_vars : ∀ i, (vars i).sum = sz i

instance (priority := low) Parts.one {ι : Type} (sz : ι → ℕ) : Parts sz := ⟨fun i => [sz i], fun _ => rfl⟩

/-- A family of situations: what a program is given in each, and the number in which its time is polynomial. -/
structure Ctx : Type 1 where
  ι : Type
  inp : ι → BinaryTree
  sz : ι → ℕ
  [parts : Parts sz]

attribute [instance] Ctx.parts

instance Ctx.partsAt (Γ : Ctx) {κ : Type} (φ : κ → Γ.ι) : Parts fun k => Γ.sz (φ k) :=
  ⟨fun k => Γ.parts.vars (φ k), fun k => Γ.parts.sum_vars (φ k)⟩

namespace Ctx

/-- The object `x i` is given, and its size counts. -/
@[expose, reducible] def given {ι : Type} {α : ι → Type} [∀ i, Enc (α i)] (x : ∀ i, α i) : Ctx :=
  ⟨ι, fun i => enc (x i), fun i => leafCount (x i)⟩

/-- Any object of `α` is given. -/
@[expose, reducible] def of (α : Type) [Enc α] : Ctx := given fun x : α => x

/-- Situations `p` with the input `inp p` and the size of the situation `π p` of `Γ`. -/
@[expose, reducible] def pull (Γ : Ctx) {κ : Type} (π : κ → Γ.ι) (inp : κ → BinaryTree) : Ctx :=
  ⟨κ, inp, fun p => Γ.sz (π p)⟩

/-- The same with one more part `m p` of the size. -/
@[expose, reducible] def over (Γ : Ctx) {ι : Type} (π : ι → Γ.ι) (inp : ι → BinaryTree) (m : ι → ℕ) : Ctx :=
  @Ctx.mk ι inp (fun p => Γ.sz (π p) + m p)
    ⟨fun p => m p :: Γ.parts.vars (π p), fun p => by rw [List.sum_cons, Γ.parts.sum_vars, Nat.add_comm]⟩

/-- One more object is given, of which `P` is known. -/
@[expose, reducible] def ext (Γ : Ctx) (α : Γ.ι → Type) [∀ i, Enc (α i)] (P : ∀ i, α i → Prop) : Ctx :=
  Γ.over (ι := Σ i, {a : α i // P i a}) (·.1) (fun p => Γ.inp p.1 ⫶ enc p.2.1) fun p => leafCount p.2.1

/-- The situations in which `P` holds. -/
@[expose, reducible] def sub (Γ : Ctx) (P : Γ.ι → Prop) : Ctx := Γ.pull (κ := {i // P i}) (·.1) fun p => Γ.inp p.1

/-- A family over the situations with one more object is a function of the object. -/
theorem exists_curry {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} {X : ∀ i, α i → Sort*}
    (other : ∀ i a, X i a) (u : ∀ p : (Γ.ext α P).ι, X p.1 p.2.1) :
    ∃ k : ∀ i a, X i a, u = fun p : (Γ.ext α P).ι => k p.1 p.2.1 := by
  classical
  exact ⟨fun i a => if h : P i a then u ⟨i, a, h⟩ else other i a,
    funext fun p => by simp only [dite_eq_left p.2.2]⟩

/-- The sizes of the situation `j` of `Δ` bound those of the situation `φ j` of `Γ`, each by its own polynomial. -/
@[expose] def Bounds (Δ Γ : Ctx) (φ : Δ.ι → Γ.ι) : Prop :=
  ∃ᵈ σ : ℕ → Pol × Pol, ∀ j, Pol.Bounds σ (Γ.parts.vars (φ j)) (Δ.parts.vars j)

namespace Bounds

variable {Γ Δ Θ : Ctx} {φ : Γ.ι → Δ.ι} {ι : Type} {inp : ι → BinaryTree} {m : ι → ℕ}

/-- The parts of the size are the same. -/
theorem same (e : ∀ i, Δ.parts.vars (φ i) = Γ.parts.vars i) : Γ.Bounds Δ φ := ⟨Pol.self, fun i => e i ▸ .self⟩

theorem refl : Γ.Bounds Γ fun i => i := same fun _ => rfl

/-- The bounds for the first 128 sizes are computed once. -/
theorem trans {ρ : Θ.ι → Γ.ι} (h : Θ.Bounds Γ ρ) (h' : Γ.Bounds Δ φ) : Θ.Bounds Δ fun j => φ (ρ j) :=
  have ⟨_, h⟩ := h; have ⟨_, h'⟩ := h'; ⟨_, fun j => ((h' _).trans (h j)).recall 128⟩

theorem pull (h : Γ.Bounds Δ φ) (π : ι → Γ.ι) : (Γ.pull π inp).Bounds Δ fun p => φ (π p) := h.imp fun _ h p => h (π p)

theorem older {π : ι → Γ.ι} (h : Γ.Bounds Δ φ) : (Γ.over π inp m).Bounds Δ fun p => φ (π p) :=
  have ⟨_, h⟩ := h; ⟨_, fun p => (h (π p)).shift⟩

/-- Each part of the size is at most the part at the same place. -/
theorem of_parts (h : ∀ i, List.Forall₂ (· ≤ ·) (Δ.parts.vars (φ i)) (Γ.parts.vars i)) : Γ.Bounds Δ φ :=
  ⟨Pol.self, fun i => .of_forall₂ (h i)⟩

end Bounds

end Ctx

/-- The tree `c i` tells two cases apart: it is a node in the case `R` and the leaf in the case `R'`. -/
abbrev TellsApart {ι : Type} (c : ι → BinaryTree) (R R' : ι → Prop) : Prop := ∀ i, R i ∧ c i ≠ nil ∨ R' i ∧ c i = nil

namespace TellsApart

variable {ι : Type} {c : ι → BinaryTree} {R R' : ι → Prop}

theorem self (c : ι → BinaryTree) : TellsApart c (c · ≠ nil) (c · = nil) := fun _ => by simp only [and_self, em']

theorem cover (h : TellsApart c R R') (i) : R i ∨ R' i := (h i).imp And.left And.left

theorem node (h : TellsApart c R R') {i} (e : c i ≠ nil) : R i := by simpa [e] using h i

theorem leaf (h : TellsApart c R R') {i} (e : c i = nil) : R' i := by simpa [e] using h i

end TellsApart

end QL
