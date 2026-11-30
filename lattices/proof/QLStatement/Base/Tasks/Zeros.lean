/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Data.Enc
public import QLStatement.Base.Math.Gaussian
public import QLStatement.Base.Tasks.Basic

/-! TRUSTED; no machine here. Approximations of the zeros of a polynomial, and computing with them. -/

public section

namespace QL

open Polynomial

instance : Enc QI := ⟨fun w => enc (w.re, w.im)⟩

namespace Roots

variable {n : ℕ}

/-- The task of [MSW15, Theorem 5]: given the coefficients of a squarefree polynomial and `q`, approximate its zeros
with absolute error at most `2^(-q)`. -/
@[expose] def task (n : ℕ) : Common.Search ((Fin (n + 1) → ℤ) × ℕ) fun _ => List QI where
  IsInstance x := Squarefree ((ofFn (n + 1) x.1).map (Int.castRingHom ℚ))
  IsSolution x l := ∃ z : List ℂ, (z : Multiset ℂ) = (ofFn (n + 1) x.1).aroots ℂ ∧
    l.Forall₂ (fun w z => ‖w.toC - z‖ ≤ (2 ^ x.2)⁻¹) z

/-- The value of `∑ p_j X^j` at `w`. -/
@[expose] def value (p : Fin n → ℚ) (w : QI) : QI := ∑ j, (p j : QI) * w ^ (j : ℕ)

/-- The coefficients of the quotient of `f = ∑ a_i X^i` by `X - w`. -/
@[expose] def quotient (a : Fin (n + 1) → ℤ) (w : QI) (j : Fin n) : QI :=
  ∑ i : Fin (n + 1), if (j : ℕ) < i then (a i : QI) * w ^ ((i : ℕ) - j - 1) else 0

/-- `f'(w)`. -/
@[expose]
def slope (a : Fin (n + 1) → ℤ) (w : QI) : QI := ∑ i : Fin (n + 1), ((i : ℕ) : QI) * (a i : QI) * w ^ ((i : ℕ) - 1)

/-- The real parts of the coefficients of `∑_w f / (f'(w) (X - w))`. -/
@[expose] def lagrangeApprox (a : Fin (n + 1) → ℤ) (l : List QI) (j : Fin n) : ℚ :=
  (l.map fun w => quotient a w j * (slope a w)⁻¹).sum.re

/-- A Lipschitz bound, on the disk of radius `2^B + 1`, for `value`, `quotient` and `slope`, if `A` bounds the sum
of the absolute values of the coefficients. -/
@[expose] def lip (n B : ℕ) (A : ℚ) : ℚ := A * (n + 1) ^ 2 * 2 ^ ((B + 1) * n)

end Roots

end QL
