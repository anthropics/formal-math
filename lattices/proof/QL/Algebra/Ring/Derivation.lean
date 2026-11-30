/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Data.Matrix.Mul
public import QL.Tactic.Small

/-! # Derivations act on matrices entry by entry -/

public section

namespace Derivation

open Matrix Finset

variable {ι R A : Type*} [Fintype ι] [CommRing R] [CommRing A] [Algebra R A] (D : Derivation R A A)

theorem matrix_map_mul (M M' : Matrix ι ι A) : (M * M').map D = M.map D * M' + M * M'.map D := by
  ext i j : 2
  simp [mul_apply, sum_add_distrib, mul_comm, add_comm]

theorem matrix_map_pow [DecidableEq ι] (M : Matrix ι ι A) (m : ℕ) :
    (M ^ (m + 1)).map D = ∑ q ∈ antidiagonal m, M ^ q.1 * M.map D * M ^ q.2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, matrix_map_mul, ih, Finset.Nat.sum_antidiagonal_succ', sum_mul, add_comm]
    simp [pow_succ, mul_assoc]

end Derivation
