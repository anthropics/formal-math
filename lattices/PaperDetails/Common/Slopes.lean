/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.EReal.Operations

/-! # Concave functions on `{0, …, r}`; hulls of plots; flags (paper 1) -/

@[expose] public section

namespace QL

/-- Definition 10.9: a function on `{0, …, r}` is concave if its second differences are nonpositive. -/
def ConcaveUpTo (r : ℕ) (u : ℕ → ℝ) : Prop := ∀ g, g + 2 ≤ r → u g + u (g + 2) ≤ 2 * u (g + 1)

/-- The points on or below the convex hull of `P`. -/
def underHull (P : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {p | ∃ y, (p.1, y) ∈ convexHull ℝ P ∧ p.2 ≤ y}

/-- The function whose graph is the upper boundary of the convex hull of `P`, at the `x` over which the hull has a
highest point. -/
noncomputable def upperBoundary (P : Set (ℝ × ℝ)) (x : ℝ) : ℝ := sSup {y | (x, y) ∈ convexHull ℝ P}

/-- The vertices of this boundary. -/
def upperVertices (P : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := (underHull P).extremePoints ℝ

/-- The upper boundary of the hull of points over natural numbers, at the natural numbers. -/
noncomputable def majorant (P : Set (ℕ × ℝ)) (g : ℕ) : ℝ := upperBoundary (Prod.map (↑) id '' P) g

variable {α : Type} [Lattice α] [BoundedOrder α]

/-- A chain `0 = Y_0 ⊆ … ⊆ Y_p = M`, from the least element to the greatest. -/
structure IsWeakFlag (Y : ℕ → α) (p : ℕ) : Prop where
  zero : Y 0 = ⊥
  last : Y p = ⊤
  le : ∀ i < p, Y i ≤ Y (i + 1)

/-- A flag `0 = Y_0 ⊊ … ⊊ Y_p = M`. -/
structure IsFlag (Y : ℕ → α) (p : ℕ) : Prop extends IsWeakFlag Y p where
  ne : ∀ i < p, Y i ≠ Y (i + 1)

end QL
