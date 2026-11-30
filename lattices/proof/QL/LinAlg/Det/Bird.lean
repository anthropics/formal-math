/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import all Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness

/-! # Bird's algorithm computes the determinant

Mathlib has this statement on matrices as a private step of the one on arrays; `import all` reads it. -/

open BirdDet.Spec in
public theorem Matrix.det_eq_bird {R : Type} [CommRing R] : ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) R),
    A.det = if h : 0 < n then (-1) ^ (n - 1) * (stepEntry A)^[n - 1] A ⟨0, h⟩ ⟨0, h⟩ else 1
  | 0, _ => by simp
  | _ + 1, A => by simp [BirdDet.birdDetSpec_eq_det, birdDetSpec_succ]
