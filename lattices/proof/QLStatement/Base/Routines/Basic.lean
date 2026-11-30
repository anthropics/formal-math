/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tie.Text.Loops
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

/-! TRUSTED; no machine here. Routines that are texts. Readings in textbook form: `QL/Algo/Readings`. -/

public section

/-! ## Bisection -/

namespace QL.Alg

variable {S : Interface}

/-- A round of a bisection; the state is the interval. -/
@[expose] def halve (line : List ℕ) (low : ℤ → Alg S Bool) (p : ℤ × ℤ) : Alg S (ℤ × ℤ ⊕ ℤ) := do
  let _ ← Alg.step line p
  if p.1 + 1 < p.2 then
    let middle := (p.1 + p.2) / 2
    pure (.inl (if ← low middle then (middle, p.2) else (p.1, middle)))
  else pure (.inr p.1)

/-- Bisection, for a test that is taken to hold at `lo` and to fail at `hi`: an integer at which it holds, and fails at
the next one. -/
@[expose] def bisection (line : List ℕ) (low : ℤ → Alg S Bool) (lo hi : ℤ) : Alg S ℤ := .loop (halve line low) (lo, hi)

end QL.Alg

/-! ## The extended Euclidean algorithm for several integers -/

namespace QL

/-- A remainder `r = s x + t y` with the coefficients `(s, t)`. -/
abbrev Remainder : Type := ℕ × ℤ × ℤ

/-- One division with remainder; the algorithm ends with the last remainder that is not zero. -/
@[expose] def Remainder.divide (p : Remainder × Remainder) : Remainder × Remainder ⊕ Remainder :=
  if p.1.1 = 0 then .inr p.2 else .inl ((p.2.1 % p.1.1, p.2.2 - (p.2.1 / p.1.1 : ℕ) • p.1.2), p.1)

/-- One more integer `a`: from `g = ∑ u_i a_i` to `gcd(a, g) = s a + t g`. -/
@[expose] def Alg.gcdWith {S : Interface} (line : List ℕ) (a : ℤ) (r : ℕ × List ℤ) : Alg S (ℕ × List ℤ) := do
  let c ← loop (fun p => .step (line ++ [1]) (Remainder.divide p)) ((a.natAbs, a.sign, 0), (r.1, 0, 1))
  .step (line ++ [2]) (c.1, c.2.1 :: r.2.map (c.2.2 * ·))

/-- Coefficients `u` with `∑ u_i a_i = gcd(a)`. -/
@[expose] def Alg.euclid {S : Interface} {k : ℕ} (line : List ℕ) (a : Fin k → ℤ) : Alg S (Fin k → ℤ) := do
  let r ← forEach (List.ofFn a).reverse (0, []) (gcdWith line)
  Pure.pure fun i => r.2.getD i 0

end QL
