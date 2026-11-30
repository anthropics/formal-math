/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Given.Family

/-! # Tuples whose members count separately -/

public section

namespace QL

/-- One more object is given, in front; its size is a part of its own. -/
@[expose, reducible] def Ctx.cons (α : Type) [Enc α] (Γ : Ctx) : Ctx :=
  Γ.over (ι := α × Γ.ι) (·.2) (fun p => enc p.1 ⫶ Γ.inp p.2) fun p => leafCount p.1

variable {α : Type} [Enc α] {Γ Δ : Ctx}

theorem Ctx.cons_le_ext : (Γ.cons α).Le (Γ.all fun _ => α) fun p => ⟨p.2, p.1, trivial⟩ :=
  ⟨Computes.inp.tl.cons Computes.inp.hd, .same fun _ => rfl⟩

theorem Ctx.ext_le_cons : (Γ.all fun _ => α).Le (Γ.cons α) fun p => (p.2.1, p.1) :=
  ⟨Computes.inp.tl.cons Computes.inp.hd, .same fun _ => rfl⟩

theorem Poly.head : Poly (Γ.cons α) fun p => p.1 := Poly.var.le Ctx.cons_le_ext

theorem Ctx.Le.tail : (Γ.cons α).Le Γ fun p => p.2 := Ctx.cons_le_ext.trans Ctx.Le.refl.ext

theorem Ctx.Le.cons {x : Δ.ι → α} {φ : Δ.ι → Γ.ι} (hx : Poly Δ x) (hφ : Δ.Le Γ φ) :
    Δ.Le (Γ.cons α) fun j => (x j, φ j) := (hφ.cut hx fun _ => trivial).trans ext_le_cons

/-- Two numbers in unary. -/
abbrev Ctx.nums₂ : Ctx := (Ctx.of UnaryNumber).cons UnaryNumber

variable {a b : Γ.ι → ℕ}

theorem Ctx.le_nums₂ (ha : PolyU Γ a) (hb : PolyU Γ b) : Γ.Le nums₂ fun i => (⟨a i⟩, ⟨b i⟩) :=
  .cons ha (.call hb)

theorem Ctx.nums₂_fst : PolyU nums₂ fun p => p.1.n := Poly.head
theorem Ctx.nums₂_snd : PolyU nums₂ fun p => p.2.n := Poly.self.le .tail

end QL
