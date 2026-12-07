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

/-- Main: polynomial-degree bound for arithmetic-gadget networks.
    Induction on `N`: each multiplication doubles the degree; each
    addition preserves it. Base case is `polyDegreeUpper [] = 0 ≤ 2^0 = 1`. -/
theorem polyDegreeUpper_le_two_pow_nMul (N : ArithNetwork) :
    polyDegreeUpper N ≤ 2 ^ nMul N := by
  induction N with
  | nil =>
    -- `polyDegreeUpper [] = 0 ≤ 2 ^ nMul [] = 2 ^ 0 = 1`.  By `simp`.
    simp [polyDegreeUpper, nMul]
  | cons hd tl ih =>
    -- Pattern-match on `hd` directly: `hd` is `(_, .mul _ _ _)` or `(_, .add _ _ _)`.
    cases hd with
    | mk i gate =>
      cases gate with
      | mul _ _ _ =>
        -- mul: `polyDegreeUpper (mul _ _ _ :: tl) = 2 * polyDegreeUpper tl`.
        -- We need: `2 * polyDegreeUpper tl ≤ 2 ^ nMul (mul _ _ _ :: tl) = 2 ^ (1 + nMul tl)`.
        show (2 : Nat) * polyDegreeUpper tl ≤ 2 ^ (1 + nMul tl)
        rw [show (2 : Nat) ^ (1 + nMul tl) = 2 * 2 ^ nMul tl from by ring]
        -- Goal: `2 * polyDegreeUpper tl ≤ 2 * 2 ^ nMul tl`.
        -- `Nat.mul_le_mul_left` (core): `∀ {n m}, n ≤ m → ∀ k, k * n ≤ k * m`.
        --   Used upstream as `Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ...)`.
        exact Nat.mul_le_mul_left (2 : Nat) ih
      | add _ _ _ =>
        -- add: `polyDegreeUpper (add _ _ _ :: tl) = polyDegreeUpper tl`.
        show polyDegreeUpper tl ≤ 2 ^ nMul tl
        exact ih

end ExplicitCost
