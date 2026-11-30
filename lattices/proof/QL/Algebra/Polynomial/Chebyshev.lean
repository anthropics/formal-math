/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import QL.Tactic.Small

/-! # The polynomials `C_j` of Chebyshev at `y + 1/y` -/

public section

namespace QL

open Polynomial

theorem aeval_chebyshevC {R A : Type} [CommRing R] [Ring A] [Algebra R A] {y y' : A} (h : y * y' = 1) (h' : y' * y = 1)
    (j : ℕ) : aeval (y + y') (Chebyshev.C R j) = y ^ j + y' ^ j := by
  induction j using Nat.twoStepInduction with
  | zero => simp [one_add_one_eq_two, map_ofNat]
  | one => simp
  | more j ih ih' =>
    rw [Nat.cast_add, Nat.cast_ofNat, Chebyshev.C_add_two, map_sub, map_mul, aeval_X, ih,
      ← Nat.cast_add_one, ih', add_mul, mul_add, mul_add, ← pow_succ', ← pow_succ', pow_succ' y', pow_succ' y j,
      ← mul_assoc, ← mul_assoc y' y, h, h', one_mul, one_mul]
    abel

/-- P01 Lemma 15.3: `C_j(y + 1/y) = y^j + y^(-j)`. -/
theorem eval_chebyshevC {L : Type} [Field L] {y : L} (hy : y ≠ 0) (j : ℕ) :
    (Chebyshev.C L j).eval (y + y⁻¹) = y ^ j + y⁻¹ ^ j :=
  aeval_chebyshevC (R := L) (mul_inv_cancel₀ hy) (inv_mul_cancel₀ hy) j

end QL
