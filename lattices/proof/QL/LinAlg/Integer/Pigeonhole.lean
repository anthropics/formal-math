/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fintype.Pigeonhole

/-! # Short integer vectors in the kernel of a map to a finite group -/

public section

/-- The pigeonhole principle. -/
theorem AddMonoidHom.exists_small_kernel {ι G : Type} [Fintype ι] [AddGroup G] [Finite G] (f : (ι → ℤ) →+ G) {b : ℕ}
    (h : Nat.card G < (b + 1) ^ Fintype.card ι) : ∃ z : ι → ℤ, z ≠ 0 ∧ (∀ i, |z i| ≤ b) ∧ f z = 0 := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨x, y, ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : ι → Fin (b + 1) => f fun i => (x i : ℕ))
    (by simpa [Nat.card_eq_fintype_card] using h)
  refine ⟨(fun i => ((x i : ℕ) : ℤ)) - fun i => ((y i : ℕ) : ℤ), fun e => ne (funext fun i => Fin.ext ?_),
    fun i => ?_, by rw [map_sub, same, sub_self]⟩
  · exact_mod_cast congrFun (sub_eq_zero.1 e) i
  · have := (x i).2
    have := (y i).2
    simp only [Pi.sub_apply, abs_le]
    omega
