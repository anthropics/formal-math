/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Matrices in blocks: a first row and column, shears, Schur complements. -/

@[expose] public section

namespace QL

open Matrix

/-- The first `a` and the last `m` indices. -/
def finSplit (a m : ℕ) : Fin a ⊕ Fin m ≃ Fin (m + a) := finSumFinEquiv.trans (finCongr (add_comm a m))

/-- A matrix from its corner, its first column and the rest; the first row is zero otherwise. -/
def lowerCons {n : ℕ} {R : Type*} [CommRing R] (h : R) (c : Fin n → R) (M : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  reindex (finSplit 1 n) (finSplit 1 n) (fromBlocks (diagonal fun _ => h) 0 (replicateCol _ c) M)

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The shear `S_X : (y₁, y₂) ↦ (y₁, y₂ + Xᵀ y₁)`. -/
def shear {R : Type*} [CommRing R] (X : Matrix ι κ R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R := fromBlocks 1 0 Xᵀ 1

/-- The Schur complement at the block of the coordinates `e j`: `((Ω⁻¹)_ii)⁻¹`. -/
noncomputable def sch [Fintype ι] [Fintype κ] {R : Type*} [Field R] (e : κ → ι) (Ω : Matrix ι ι R) : Matrix κ κ R :=
  (Ω⁻¹.submatrix e e)⁻¹

end QL
