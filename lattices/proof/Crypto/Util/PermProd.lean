/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Defs
public import Mathlib.Algebra.Group.End
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Products of permutations along a list -/

namespace Crypto

open Equiv

variable {α J : Type*} {σ : J → Perm α} {l : List J} {x y : α}

/-- A point that no factor moves stays. -/
public theorem prod_map_apply_of_fixed (h : ∀ j ∈ l, σ j x = x) : (l.map σ).prod x = x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨ha, h⟩ := List.forall_mem_cons.1 h
    rw [List.map_cons, List.prod_cons, Perm.mul_apply, ih h, ha]

/-- If one factor takes `x` to `y` and the others fix both, the product takes `x` to `y`. -/
public theorem prod_map_apply (nd : l.Nodup) {j : J} (hj : j ∈ l) (move : σ j x = y)
    (fixed : ∀ i ∈ l, i ≠ j → σ i x = x ∧ σ i y = y) : (l.map σ).prod x = y := by
  induction l with
  | nil => cases hj
  | cons a l ih =>
    obtain ⟨ha, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨first, rest⟩ := List.forall_mem_cons.1 fixed
    rw [List.map_cons, List.prod_cons, Perm.mul_apply]
    rcases List.mem_cons.1 hj with rfl | hj
    · rw [prod_map_apply_of_fixed (l := l) fun i hi => (rest i hi fun e => ha (e ▸ hi)).1, move]
    · rw [ih nd hj rest, (first fun e => ha (e ▸ hj)).2]

/-- Involutions in reverse order undo their product. -/
public theorem prod_map_reverse (inv : ∀ j, (σ j)⁻¹ = σ j) : (l.reverse.map σ).prod = (l.map σ).prod⁻¹ := by
  rw [List.prod_inv_reverse, List.map_map, List.map_reverse, show (·⁻¹) ∘ σ = σ from funext inv]

end Crypto
