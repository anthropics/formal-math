/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Basic

/-! # Objects that are computed once, at the start of a program

`Γ.After J`: a preparation computes `w i` in the situation `i`, and `J w` holds; usually `J w` is a judgment on
`Γ.on w`, where programs read what was prepared. The situations and the bounds are those of `Γ`. -/

public section

namespace QL

variable {Γ Δ : Ctx} {v w : Γ.ι → BinaryTree} {α : Γ.ι → Type} [∀ i, Enc (α i)] {a : ∀ i, α i}
  {J J' : (Γ.ι → BinaryTree) → Prop}

/-- The situations and sizes of `Γ`, in which `w` is given. -/
@[expose, reducible] def Ctx.on (Γ : Ctx) (w : Γ.ι → BinaryTree) : Ctx := Γ.pull (fun i => i) w

/-- Beside the input, `v` is given. -/
abbrev Ctx.holding (Γ : Ctx) (v : Γ.ι → BinaryTree) : Ctx := Γ.on fun i => Γ.inp i ⫶ v i

/-- The object `x` alone is given. -/
abbrev Ctx.knowing (Γ : Ctx) {α : Γ.ι → Type} [∀ i, Enc (α i)] (x : ∀ i, α i) : Ctx := Γ.on fun i => enc (x i)

/-- `J w` holds of some `w` that is computed from the input and contains it. -/
@[expose, extract_unfold] def Ctx.After (Γ : Ctx) (J : (Γ.ι → BinaryTree) → Prop) : Prop :=
  ∃ w, Γ.Le (Γ.on w) (fun i => i) ∧ (Γ.on w).Le Γ (fun i => i) ∧ J w

namespace Ctx.Le

theorem on (h : Computes Γ w) : Γ.Le (Γ.on w) fun i => i := toPull refl h

/-- What is held is not read. -/
theorem holding : (Γ.holding v).Le Γ fun i => i := refl.pull Computes.inp.hd

/-- What was prepared for `Δ` is held. -/
theorem held {φ : Γ.ι → Δ.ι} (h : Γ.Le Δ φ) {w : Δ.ι → BinaryTree} : (Γ.holding fun i => w (φ i)).Le (Δ.on w) φ :=
  ⟨Computes.inp.tl, h.bounds⟩

end Ctx.Le

theorem Poly.knowing {x : ∀ i, α i} (h : PBd Γ fun i => leafCount (x i)) : Poly (Γ.knowing x) x := ⟨.inp, h⟩

/-- A bound on what is computed from a small object. -/
theorem PBd.of_knowing (x : ∀ i, α i) {n : Γ.ι → ℕ} (h : PBd Γ fun i => leafCount (x i))
    (hn : Poly (Γ.knowing x) x → PolyU (Γ.knowing x) n) : PBd Γ n := (hn (.knowing h)).bd

/-- The object is read, not computed again. -/
theorem Poly.held (ha : Poly Γ a) : Poly (Γ.holding fun i => enc (a i)) a := ⟨Computes.inp.tl, ha.size⟩

namespace Ctx.After

/-- Nothing more is prepared. -/
theorem now (h : J Γ.inp) : Γ.After J := ⟨_, .refl, .refl, h⟩

/-- One preparation after the other. -/
theorem bind (h : Γ.After J) (h' : ∀ w, J w → (Γ.on w).After J') : Γ.After J' :=
  have ⟨w, up, down, h⟩ := h
  have ⟨w', up', down', h'⟩ := h' w h
  ⟨w', up.trans up', down'.trans down, h'⟩

private theorem hold_val (hv : Computes Γ v) (h : (Γ.holding v).After J) : Γ.After J :=
  have ⟨w, up, down, h⟩ := h
  ⟨w, .on (up.inp.le (.on (Computes.inp.cons hv))), ⟨(Le.holding (v := v)).inp.le down, .refl⟩, h⟩

/-- The object `a` is computed once and held. -/
theorem hold (ha : Poly Γ a) (h : Poly (Γ.holding fun i => enc (a i)) a → (Γ.holding fun i => enc (a i)).After J) :
    Γ.After J := hold_val ha.computes (h ha.held)

/-- The same, for any input `v` from which the former input and `a` are read. -/
theorem next (ha : Poly Γ a) (h : ∀ v, (Γ.on v).Le Γ (fun i => i) → Poly (Γ.on v) a → (Γ.on v).After J) :
    Γ.After J := hold ha (h _ .holding)

end Ctx.After

end QL
