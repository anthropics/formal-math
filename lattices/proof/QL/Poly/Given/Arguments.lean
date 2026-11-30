/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Basic

/-! # The arguments of a rule are given

The rule is then a subroutine whose program does not depend on how the arguments are computed. The extractor finds the
rules `give`, `allow`, `given` and `allowed` by their names. -/

public section

namespace QL

open QL.BinaryTree

/-- Nothing is given. -/
@[expose, reducible] def Ctx.bare (ι : Type) : Ctx := @Ctx.mk ι (fun _ => nil) (fun _ => 0) ⟨fun _ => [], fun _ => rfl⟩

/-- The tree `v i` is given in addition. -/
@[expose, reducible] def Ctx.give (Δ : Ctx) (v : Δ.ι → BinaryTree) : Ctx :=
  Δ.over (fun i => i) (fun i => Δ.inp i ⫶ v i) fun i => (v i).size

/-- The number `n i` counts as a size in addition. -/
@[expose, reducible] def Ctx.allow (Δ : Ctx) (n : Δ.ι → ℕ) : Ctx := Δ.over (fun i => i) Δ.inp n

variable {Γ Δ : Ctx} {v w : Δ.ι → BinaryTree} {m n : Δ.ι → ℕ} {φ : Γ.ι → Δ.ι}

/-- Bounds and programs stay valid when more is given or allowed. -/
theorem PBd.give (h : PBd Δ m) (v) : PBd (Δ.give v) m := h.older
theorem PBd.allow (h : PBd Δ m) (n) : PBd (Δ.allow n) m := h.older
/-- What is allowed is bounded. -/
theorem PBd.allowed (Δ : Ctx) (n) : PBd (Δ.allow n) n := .newest

/-- What is given is computed. -/
theorem PolyT.given (Δ : Ctx) (v) : PolyT (Δ.give v) v := ⟨Computes.inp.tl, .newest⟩
theorem PolyT.give (h : PolyT Δ w) (v) : PolyT (Δ.give v) w := ⟨h.1.beside, h.2.give v⟩
theorem PolyT.allow (h : PolyT Δ w) (n) : PolyT (Δ.allow n) w := ⟨h.1.older, h.2.allow n⟩

/-- A situation provides what a subroutine is given: nothing, a tree that it computes, a number that it bounds. -/
theorem Ctx.Le.bare (Γ : Ctx) : Γ.Le (.bare Γ.ι) fun i => i :=
  ⟨.const _, fun _ => (.one 1 [], .one 1 []), fun _ _ => by simp [Parts.vars, Monomial.evalMax]⟩
theorem Ctx.Le.give (hφ : Γ.Le Δ φ) (v) (h : PolyT Γ fun j => v (φ j)) : Γ.Le (Δ.give v) φ :=
  toOver hφ (hφ.inp.cons h.1) h.2
theorem Ctx.Le.allow (hφ : Γ.Le Δ φ) (n) (h : PBd Γ fun j => n (φ j)) : Γ.Le (Δ.allow n) φ := toOver hφ hφ.inp h

end QL
