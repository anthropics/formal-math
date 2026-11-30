/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.Positive

/-! TRUSTED; no machine here. Inner products, and positive definite operators on a Euclidean space. -/

@[expose] public noncomputable section

/-- `B` is an inner product: symmetric and positive definite. -/
structure QL.IsInner {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] (B : LinearMap.BilinForm R V) [LT R] :
    Prop where
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, x ≠ 0 → 0 < B x x

namespace QL.Operator

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Linear maps of `V`; `A ≤ B` is Mathlib's Loewner order `A ⪯ B` (`B - A` is symmetric and positive semidefinite). -/
abbrev Op (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] : Type := V →L[ℝ] V

/-- The bilinear form `xᵀ X y`. -/
def form (X : Op V) : LinearMap.BilinForm ℝ V := (innerₗ V).compl₂ X.toLinearMap

/-- `X ∈ Pos(V)`: symmetric and positive definite. -/
abbrev IsPositiveDefinite (X : Op V) : Prop := IsInner (form X)

end QL.Operator
