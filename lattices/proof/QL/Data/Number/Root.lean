/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Rat.Root
public import QL.Data.Number.Rat

/-! # Polynomial time: integer roots -/

public section

namespace QL.Poly

variable {Γ : Ctx}

private theorem nthRoot_succ {k x : Γ.ι → ℕ} (hk : PolyU Γ k) (hx : Poly Γ x) :
    Poly Γ fun i => (k i + 1).nthRoot (x i) := by
  have le (i) : (k i + 1).nthRoot (x i) ≤ x i :=
    (Nat.le_self_pow (k i).add_one_ne_zero _).trans (Nat.pow_nthRoot_le (.inl (k i).add_one_ne_zero))
  refine binarySearch hx le ((nat_le (nat_pow var hk.un_succ.weaken) hx.weaken).congr_iff fun p => ?_)
  exact (Nat.le_nthRoot_iff (k p.1).add_one_ne_zero).symm

@[poly] theorem nthRoot {k x : Γ.ι → ℕ} (hk : PolyU Γ k) (hx : Poly Γ x) : Poly Γ fun i => (k i).nthRoot (x i) :=
  (ite' (hk.toPoly.eq (const 0)) (const 1) (nthRoot_succ hk.un_pred hx)).congr fun i => by cases k i <;> simp

@[poly] theorem rootAbove {a p : Γ.ι → ℕ} {L : Γ.ι → ℚ} (hL : Poly Γ L) (ha : PolyU Γ a) (hp : Poly Γ p) :
    Poly Γ fun i => rootAbove (L i) (a i) (p i) := by
  poly [QL.rootAbove]

end QL.Poly
