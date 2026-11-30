/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import QL.Tactic.Small

/-! # Averages over finite types: pairs, independent coordinates, homomorphisms -/

public section

open Finset Function
open scoped BigOperators

namespace Fintype

variable {α β M : Type*} [Fintype α] [Fintype β] [AddCommMonoid M] [Module ℚ≥0 M]

theorem expect_add_right [AddGroup α] (g : α → M) (v : α) : 𝔼 u, g (u + v) = 𝔼 u, g u :=
  expect_equiv (Equiv.addRight v) _ _ fun _ => rfl

/-- The sum of a uniform element and an independent element is uniform. -/
theorem expect_expect_add [AddGroup α] [Nonempty β] (F : α → M) (φ : β → α) : 𝔼 x, 𝔼 y, F (x + φ y) = 𝔼 x, F x := by
  rw [expect_comm]
  simp only [expect_add_right F, expect_const]

/-- The image of a uniform element under a surjective homomorphism is uniform. -/
theorem expect_comp_of_surjective [AddGroup α] [AddGroup β] (φ : α →+ β) (hφ : Surjective φ) (f : β → M) :
    𝔼 a, f (φ a) = 𝔼 b, f b := by
  have shift (b : β) : 𝔼 a, f (b + φ a) = 𝔼 a, f (φ a) := by
    obtain ⟨a₀, rfl⟩ := hφ b
    exact expect_equiv (Equiv.addLeft a₀) _ _ fun a => by simp
  simp only [← expect_expect_add f φ, shift, expect_const]

/-- A homomorphism onto a finite group preserves shares. -/
theorem _root_.AddMonoidHom.card_preimage_div {G H K : Type*} [AddGroup G] [AddGroup H] [Finite G] [Semifield K]
    [CharZero K] {f : G →+ H} (hf : Surjective f) (S : Set H) :
    (Nat.card (f ⁻¹' S) : K) / Nat.card G = Nat.card S / Nat.card H := by
  classical
  have := Fintype.ofFinite G
  have := Fintype.ofSurjective f hf
  simpa [expect_eq_sum_div_card, Fintype.card_subtype] using
    expect_comp_of_surjective f hf fun b => if b ∈ S then (1 : K) else 0

end Fintype
