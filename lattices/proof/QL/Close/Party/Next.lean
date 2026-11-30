/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Run.Party.Texts.Tape
import QL.Close.Short.ToPoly
import QL.Text.Party.Laws
import QL.Close.Short.FP
public import QL.Machine.Table.Tabled
public import QL.Host.Stacks.Plain
import QL.Prob.Uniform.Coins

/-! # The trusted polynomial `polyIn`; objects that are written as a value -/

public section

namespace QL

open Cryptography Process Machine QL.BinaryTree

/-- A polynomial bound is below one of the trusted form. -/
theorem PBd.exists_polyIn {ι : Type} {α : ι → Type} [∀ i, Enc (α i)]
    {x : ∀ i, α i} {n : ι → ℕ} (h : PBd (.given x) n) : ∃ᵈ c : ℕ, ∀ i, n i ≤ polyIn c (x i) := by
  obtain ⟨d, bound⟩ := h.exists_lt
  refine ⟨d.1 + d.2, fun i => (bound i).le.trans ?_⟩
  have pos : 0 < leafCount (x i) := size_pos _
  rw [polyIn, length_bitsOf, pow_add]
  dsimp only
  gcongr <;> omega

/-- The trusted polynomial is computed in unary. -/
theorem polyU_polyIn {Γ : Ctx} {α : Γ.ι → Type} [∀ i, Enc (α i)]
    {x : ∀ i, α i} (h : Poly Γ x) (c : ℕ) : PolyU Γ fun i => polyIn c (x i) :=
  (((Poly.un_const 2).un_mul h.un_leafCount).un_pow c).congr fun i => by
    simp only [polyIn, length_bitsOf]

end QL

/-! ## Objects that are written as a value -/

namespace QL

open Cryptography Process

section

/-- An object `x`, written as the value `g x`. -/
@[expose] def Cryptography.Logged {X Z : Type} (_g : X → Z) : Type := X

instance {X Z : Type} [Enc Z] {g : X → Z} : Enc (Logged g) := ⟨fun x => enc (g x)⟩

end

end QL
