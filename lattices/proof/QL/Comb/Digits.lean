/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Logic.Equiv.Fin.Basic
public import QL.Tactic.Small
import QL.Comb.Sums

/-! # The two digits of `a * n + b` -/

public section

variable {a a' b b' m n : ℕ}

theorem Nat.mul_add_div_of_lt (h : b < n) : (a * n + b) / n = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt h), Nat.div_eq_of_lt h, Nat.zero_add]

theorem Nat.eq_of_mul_add_eq (h : b < n) (h' : b' < n) (e : a * n + b = a' * n + b') : a = a' ∧ b = b' :=
  ⟨by simpa only [mul_add_div_of_lt, h, h'] using congrArg (· / n) e,
    by simpa only [mul_add_mod_of_lt, h, h'] using congrArg (· % n) e⟩

@[simp] theorem Fin.divNat_finProdFinEquiv (i : Fin m) (j : Fin n) : (finProdFinEquiv (i, j)).divNat = i :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, j))

@[simp] theorem Fin.modNat_finProdFinEquiv (i : Fin m) (j : Fin n) : (finProdFinEquiv (i, j)).modNat = j :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, j))

/-- The numbers below `m n` by their two digits. -/
theorem List.range_mul (m n : ℕ) : range (m * n) = (range m).flatMap fun a => (range n).map (a * n + ·) := by
  induction m with
  | zero => simp
  | succ m ih => simp [Nat.succ_mul, range_add, range_succ (n := m), ih]

namespace Finset

variable {M : Type*} [CommMonoid M]

@[to_additive]
theorem prod_range_blocks (f : ℕ → M) (m n : ℕ) :
    ∏ i ∈ range (m * n), f i = ∏ a ∈ range m, ∏ b ∈ range n, f (a * n + b) := by
  simp only [← List.prod_map_range, List.range_mul, List.flatMap_def, List.map_flatten, List.prod_flatten,
    List.map_map, Function.comp_def]

@[to_additive sum_range_two_mul]
theorem prod_range_two_mul (f : ℕ → M) (n : ℕ) :
    ∏ i ∈ range (2 * n), f i = ∏ j ∈ range n, (f (2 * j) * f (2 * j + 1)) := by
  simp [mul_comm 2, prod_range_blocks, prod_range_succ]

end Finset
