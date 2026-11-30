/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Poly.Basic

/-! # Sizes that are roots of a larger number -/

public section

namespace QL

open Monomial

/-- The power `(ρ j).1` of size `j` and the power `(ρ j).2` of the sum of the sizes from `j` on are at most `K`, up to
adding one. -/
@[expose] def Roots (ρ : ℕ → ℕ × ℕ) (v : List ℕ) (K : ℕ) : Prop :=
  ∀ j, (0 < (ρ j).1 ∧ ((v.drop j).headD 0 + 1) ^ (ρ j).1 ≤ K + 1) ∧
    0 < (ρ j).2 ∧ ((v.drop j).sum + 1) ^ (ρ j).2 ≤ K + 1

/-- The exponent of `K + 1` that bounds a monomial in the sizes from `j` on. -/
@[expose] def rootExp (ρ : ℕ → ℕ × ℕ) : ℕ → Monomial → ℕ
  | _, [] => 0
  | j, [t] => (t.deg + (ρ j).2 - 1) / (ρ j).2
  | j, a :: b :: r => (a.deg + (ρ j).1 - 1) / (ρ j).1 + rootExp ρ (j + 1) (b :: r)

theorem pow_le_of_root {x K e : ℕ} (h : 0 < e ∧ (x + 1) ^ e ≤ K + 1) (a : ℕ) :
    (x + 1) ^ a ≤ (K + 1) ^ ((a + e - 1) / e) :=
  calc (x + 1) ^ a ≤ (x + 1) ^ (e * ((a + e - 1) / e)) :=
        Nat.pow_le_pow_right x.succ_pos (by have := Nat.lt_mul_div_succ (a + e - 1) h.1; grind)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left h.2 _

private theorem Roots.eval_le {ρ v K} (h : Roots ρ v K) (j : ℕ) (a : Monomial) :
    eval a (v.drop j) ≤ (K + 1) ^ rootExp ρ j a := by
  fun_induction rootExp ρ j a with
  | case1 => exact le_rfl
  | case2 j t => exact Power.val_le_pow.trans (pow_le_of_root (h j).2 _)
  | case3 j a b r ih =>
    rw [eval, List.tail_drop, pow_add]
    exact Nat.mul_le_mul (Power.val_le_pow.trans (pow_le_of_root (h j).1 _)) ih

/-- A bound in sizes that are roots of `K` is a bound of smaller degree in `K`. -/
theorem PBd.of_roots {Γ : Ctx} {n K : Γ.ι → ℕ} {inp : Γ.ι → BinaryTree} (h : PBd Γ n) (ρ : ℕ → ℕ × ℕ)
    (roots : ∀ i, Roots ρ (Γ.parts.vars i) (K i)) : PBd ⟨Γ.ι, inp, K⟩ n :=
  have ⟨d, h⟩ := h
  ⟨d.collapse (rootExp ρ 0), fun i => (h i).trans_le (Pol.le_collapse ((roots i).eval_le 0))⟩

end QL
