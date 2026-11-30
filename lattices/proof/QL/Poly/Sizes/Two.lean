/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Sizes.Roots

/-! # Situations whose size has two parts -/

public section

namespace QL

open Monomial

/-- Bounds are polynomials in the two numbers `x i` and `y i`. -/
@[expose, reducible] def Ctx.two (ι : Type) (inp : ι → BinaryTree) (x y : ι → ℕ) : Ctx :=
  Ctx.over ⟨ι, inp, y⟩ (fun i => i) inp x

variable {ι : Type} {inp : ι → BinaryTree} {x y n : ι → ℕ}

theorem PBd.one_of_two : PBd (.two ι inp x y) x := .newest

theorem PBd.two_of_two : PBd (.two ι inp x y) y := PBd.sz.older

theorem Ctx.Le.of_two {Δ : Ctx} {φ : Δ.ι → ι} (h : Computes Δ fun j => inp (φ j)) (hx : PBd Δ fun j => x (φ j))
    (hy : PBd Δ fun j => y (φ j)) : Δ.Le (.two ι inp x y) φ := toOver (of_sz (Γ := ⟨ι, inp, y⟩) h hy) h hx

/-- The degree at the place `j` of two, a last exponent counting for both places. -/
@[expose] def Monomial.degAt (a : Monomial) (j : ℕ) : ℕ := (a.getD j (a.headD 0)).deg

private theorem eval_two (a : Monomial) (x y : ℕ) : eval a [x, y] ≤ (x + 1) ^ a.degAt 0 * (y + 1) ^ a.degAt 1 := by
  refine le_trans ?_ (Nat.mul_le_mul Power.val_le_pow Power.val_le_pow)
  rcases a with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · simp [eval]
  · simpa [eval] using Power.val_add_le
  · simp [eval]
  · simp [eval, eval_nil]

theorem PBd.exists_two (h : PBd (.two ι inp x y) n) :
    ∃ᵈ d : ℕ × ℕ × ℕ, ∀ i, n i < 2 ^ d.1 * ((x i + 1) ^ d.2.1 * (y i + 1) ^ d.2.2) :=
  have ⟨d, h⟩ := h
  have le {a z} (j) (h : a ∈ d.flat.monos) : (z + 1) ^ a.degAt j ≤ (z + 1) ^ d.flat.top (·.degAt j) :=
    Nat.pow_le_pow_right z.succ_pos (Tier.le_top (f := (·.degAt j)) h)
  ⟨(d.flat.bits, d.flat.top (·.degAt 0), d.flat.top (·.degAt 1)), fun i => (h i).trans_le <| Pol.le_flat.trans <|
    Nat.mul_le_mul Factor.le_bits (evalMax_le.2 ⟨Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)),
      fun a ha => (eval_two a _ _).trans (Nat.mul_le_mul (le 0 ha) (le 1 ha))⟩)⟩

/-- If the first part is at least the `e`-th power of the second, a power `b` of the second counts as the power `b / e`,
rounded up, of the first. -/
theorem PBd.of_two_pow {e : ℕ} (h : PBd (.two ι inp x y) n) (he : e ≠ 0) (le : ∀ i, (y i + 1) ^ e ≤ x i + 1) :
    PBd ⟨ι, inp, x⟩ n :=
  have ⟨d, h⟩ := h
  ⟨d.collapse fun a => a.degAt 0 + (a.degAt 1 + e - 1) / e, fun i => (h i).trans_le (Pol.le_collapse fun _ =>
    (eval_two ..).trans ((Nat.mul_le_mul_left _ (pow_le_of_root ⟨Nat.pos_of_ne_zero he, le i⟩ _)).trans_eq
      (pow_add ..).symm))⟩

end QL
