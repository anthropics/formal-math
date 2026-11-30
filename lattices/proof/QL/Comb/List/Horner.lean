/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
public import QL.Tactic.Small

/-! # Horner's rule -/

public section

namespace List

variable {n : ℕ}
variable {R : Type*} [Semiring R]

/-- The value at `x` of the polynomial with the coefficients `l`, the lowest first. -/
@[expose] def horner (x : R) (l : List R) : R := l.foldr (fun a v => a + x * v) 0

@[simp] theorem horner_nil (x : R) : horner x [] = 0 := rfl

@[simp] theorem horner_cons (x a : R) (l : List R) : horner x (a :: l) = a + x * horner x l := rfl

theorem horner_ofFn (x : R) (w : Fin n → R) : horner x (ofFn w) = ∑ j, x ^ j.1 * w j := by
  induction n with
  | zero => simp
  | succ n ih => simp [Fin.sum_univ_succ, ih, Finset.mul_sum, pow_succ', mul_assoc]

end List
