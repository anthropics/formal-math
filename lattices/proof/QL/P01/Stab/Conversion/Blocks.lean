/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Quantum.Uniform.Rules
public import QLStatement.P01.Lemmas.Groups.Series
public import QL.Quantum.Registers.Ctx

/-! # Groups and series on bit strings (Definition 32.13)

The group may depend on the input; the length `n` of the bit strings that represent its elements is a parameter. -/

public section

namespace QL

open F2

variable {Q : QCtx} {n : Q.par.ι → ℕ}

namespace Stab

/-- The neutral element, products and inverses are computed on the strings. -/
structure Strings.Fast (Q : QCtx) {n : Q.par.ι → ℕ} (S : ∀ j, Strings (n (Q.π j))) : Prop where
  ok : Q.Ok
  len : PolyU Q.par n
  one : Poly Q.all fun j => (S j).one
  mul : Poly (Q.on fun j => V (n (Q.π j)) × V (n (Q.π j))) fun p => (S p.1).mul p.2.1.1 p.2.1.2
  inv : Poly (Q.on fun j => V (n (Q.π j))) fun p => (S p.1).inv p.2.1
  /-- Right multiplication by `g` and by `g⁻¹` are inverse to each other. -/
  undo : ∀ j a g, (S j).mul ((S j).mul a ((S j).inv g)) g = a ∧ (S j).mul ((S j).mul a g) ((S j).inv g) = a

/-- The same for the bit strings that represent the elements of a group. -/
abbrev Coded (Q : QCtx) {n : Q.par.ι → ℕ} {G : Q.all.ι → Type} [∀ j, Group (G j)] (e : ∀ j, G j ≃ V (n (Q.π j))) :
    Prop := Strings.Fast Q fun j => .of (e j)

/-- Definition 32.13, second item: the series is computable; `ℓ`, the `μ_i` and `n` are parameters. -/
structure Computable (Q : QCtx) {n : Q.par.ι → ℕ} {G : Q.all.ι → Type} [∀ j, Group (G j)]
    (e : ∀ j, G j ≃ V (n (Q.π j))) (ℓ : Q.par.ι → ℕ) {μ : Q.par.ι → ℕ → ℕ}
    (φ : ∀ j l, V (μ (Q.π j) l) → G j) : Prop where
  coded : Coded Q e
  len : PolyU Q.par ℓ
  mu : PolyU (Q.round ℓ).par fun p => μ p.1 p.2.1.n
  phi : Poly ((Q.round ℓ).on fun p => V (μ (Q.π p.1) p.2.1.n)) fun p => e p.1.1 (φ p.1.1 p.1.2.1.n p.2.1)

/-- A pair is represented by the two strings, one after the other. -/
@[expose] def pairCode {G G' : Type} {n n' : ℕ} (e : G ≃ V n) (e' : G' ≃ V n') : G × G' ≃ V (n + n') :=
  (e.prodCongr e').trans (Fin.appendEquiv n n')

theorem _root_.QL.Poly.zeros {Γ : Ctx} {n : Γ.ι → ℕ} (hn : PolyU Γ n) : Poly Γ fun i => (0 : V (n i)) := by poly

/-- In a group the neutral element is a product of an element and its inverse. -/
theorem Coded.of {G : Q.all.ι → Type} [∀ j, Group (G j)] {e : ∀ j, G j ≃ V (n (Q.π j))} (ok : Q.Ok)
    (len : PolyU Q.par n) (mul : Poly (Q.on fun j => V (n (Q.π j)) × V (n (Q.π j)))
      fun p => e p.1 ((e p.1).symm p.2.1.1 * (e p.1).symm p.2.1.2))
    (inv : Poly (Q.on fun j => V (n (Q.π j))) fun p => e p.1 ((e p.1).symm p.2.1)⁻¹) : Coded Q e :=
  have zero := Poly.zeros (ok.poly len)
  have inverse := inv.le (Ctx.Le.refl.cut zero fun _ => trivial)
  ⟨ok, len, (mul.le (Ctx.Le.refl.cut (zero.mk inverse) fun _ => trivial)).congr fun _ => by simp [Strings.of], mul, inv,
    by simp [Strings.of]⟩

namespace Strings.Fast

variable {S : ∀ j, Strings (n (Q.π j))} (h : Fast Q S)
include h

theorem reg : Q.Reg fun j => V (n (Q.π j)) := .bits (h.ok.pbd h.len.bd)

theorem weaken {α : Q.all.ι → Type} [∀ j, Enc (α j)] {P : ∀ j, α j → Prop} (hα : Small Q.all α P) :
    Fast (Q.ext α P) fun p => S p.1 :=
  ⟨h.ok.ext hα, h.len, h.one.weaken, h.mul.le Ctx.Le.refl.ext.all, h.inv.le Ctx.Le.refl.ext.all, (h.undo ·.1)⟩

theorem weakenPar {α : Q.par.ι → Type} [∀ i, Enc (α i)] {P : ∀ i, α i → Prop} :
    Fast (Q.extPar α P) (n := fun p => n p.1) fun p => S p.1 :=
  ⟨h.ok.extPar .., h.len.weaken, h.one.weaken, h.mul.le Ctx.Le.refl.ext.all, h.inv.le Ctx.Le.refl.ext.all,
    (h.undo ·.1)⟩

end Strings.Fast

end Stab

end QL
