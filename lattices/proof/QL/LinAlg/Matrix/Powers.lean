/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.ZMod.Defs
public import QL.Tactic.Small

/-! # The entries of the powers of a matrix, as sums over walks -/

public section

namespace Matrix

open Finset

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

theorem pow_succ_apply (A : Matrix α α R) : ∀ (q : ℕ) (i j : α), (A ^ (q + 1)) i j =
    ∑ u : Fin q → α, ∏ k : Fin (q + 1), A (Fin.cons (α := fun _ => α) i u k) (Fin.snoc (α := fun _ => α) u j k)
  | 0, i, j => by simp [Fin.snoc]
  | q + 1, i, j => by
    rw [pow_succ', mul_apply, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    simp only [pow_succ_apply A q, mul_sum, Fin.consEquiv, Equiv.coe_fn_mk, ← Fin.cons_snoc_eq_snoc_cons,
      Fin.prod_univ_succ (n := q + 1), Fin.cons_zero, Fin.cons_succ]

theorem sum_diag_pow (A : Matrix α α R) (P : α → Prop) [DecidablePred P] (q : ℕ) :
    ∑ i with P i, (A ^ (q + 1)) i i = ∑ u : Fin (q + 1) → α with P (u 0), ∏ k, A (u (k - 1)) (u k) := by
  have h (i : α) (u : Fin q → α) (k) : Fin.snoc (α := fun _ => α) u i k = Fin.cons (α := fun _ => α) i u (k + 1) := by
    induction k using Fin.lastCases <;> simp
  rw [sum_filter, sum_filter, ← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  simp only [pow_succ_apply, h, Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_zero, sum_ite_irrel, sum_const_zero]
  exact sum_congr rfl fun i _ => if_congr .rfl
    (sum_congr rfl fun u _ => Fintype.prod_equiv (Equiv.addRight 1) _ _ (by simp)) rfl

end Matrix
