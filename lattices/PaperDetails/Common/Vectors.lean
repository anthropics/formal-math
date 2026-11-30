/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Rat.Floor
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.RingTheory.AdjoinRoot

/-! Small operations on vectors and matrices with finitely many coordinates. -/

@[expose] public section

/-- The matrix with the given vector of entries. -/
def Matrix.ofPairs {ι κ R : Type*} [Semiring R] : (ι × κ → R) ≃ₗ[R] Matrix ι κ R :=
  .curry R R ι κ ≪≫ₗ ofLinearEquiv R

namespace QL

open Matrix

variable {n : ℕ}

/-- A ring homomorphism, applied to each coordinate. -/
def castVec {ι A B : Type*} [Ring A] [Ring B] (f : A →+* B) : (ι → A) →ₗ[ℤ] ι → B :=
  f.toAddMonoidHom.toIntLinearMap.compLeft ι

/-- `‖z‖_∞`, the largest absolute value of a coordinate. -/
def supNorm {ι : Type} [Fintype ι] (z : ι → ℤ) : ℕ := Finset.univ.sup fun i => (z i).natAbs

/-- The pairs `i ≤ j`. -/
def upperPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n ×ˢ List.finRange n).filter fun p => p.1 ≤ p.2

/-- The first `m` members of a list, filled up with zeros. -/
def padRows {α : Type*} [Zero α] (m : ℕ) (l : List α) : Fin m → α := fun i => l.getD i 0

/-- The matrix whose columns are the first `n` members of a list. -/
def ofCols (l : List (Fin n → ℚ)) : Matrix (Fin n) (Fin n) ℚ := (of (padRows n l))ᵀ

end QL
