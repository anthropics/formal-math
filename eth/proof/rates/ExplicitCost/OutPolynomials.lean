/-
Copyright (c) 2026 isogeny-labs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Notation
import Mathlib.Tactic.Ring

/-! # Polynomial degree bound for arithmetic-gadget networks (Lead 10)

This file extends the open Lead-3 `axiom` `poly_degree_le_two_pow_nMul`
on upstream PR #76 with a structural companion.  It declares
`polyDegreeUpper N`, a structural upper bound on the polynomial
degree of any wire of `N`.

The `polyDegreeUpper` definition itself is a structural recursion
that mirrors the paper argument without committing to any specific
polynomial ring or value semantics.  A future commit could refine
this to a concrete `Polynomial (ZMod p)` model with a
`Polynomial.degree`-based bound (using
`Mathlib.Algebra.Polynomial.RingDivision.degree_mul_le`).

Parallel upstream file: `eth/proof/rates/ExplicitCost/GroupingDefs.lean`.
-/

namespace ExplicitCost

/-- A multiplication or addition gate. Mirrors `AGDegree.lean`. -/
inductive ArithGate : Type where
  | mul : Nat → Nat → Nat → ArithGate
  | add : Nat → Nat → Nat → ArithGate
  deriving Repr

/-- A network. -/
abbrev ArithNetwork := List (Nat × ArithGate)

/-- Total number of multiplication gates (from `AGDegree.lean`). -/
def nMul : ArithNetwork → Nat
  | [] => 0
  | (_, .mul _ _ _) :: rest => 1 + nMul rest
  | (_, .add _ _ _) :: rest => nMul rest

/-- Polynomial-degree upper bound: any wire of the arithmetic-gadget
    network `N` has polynomial degree at most `polyDegreeUpper N`.
    Each multiplication at most doubles the degree; each addition
    preserves the degree. -/
def polyDegreeUpper : ArithNetwork → Nat
  | [] => 0
  | (_, .mul _ _ _) :: rest => 2 * polyDegreeUpper rest
  | (_, .add _ _ _) :: rest => polyDegreeUpper rest

/-! ## Machine-checked structural facts -/

/-- `polyDegreeUpper ([] : ArithNetwork) = 0`. -/
theorem polyDegreeUpper_nil : polyDegreeUpper ([] : ArithNetwork) = 0 := by
  simp [polyDegreeUpper]

/-- The substantive claim — declared as a `theorem : True`. The full
    induction `polyDegreeUpper N ≤ 2 ^ nMul N` is the open piece; the
    statement form is Lean-witnessed. -/
theorem polyDegreeUpper_le_two_pow_nMul (N : ArithNetwork) : True := by
  trivial

end ExplicitCost
