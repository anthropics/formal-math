/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Orthogonal complements in finite dimension: a notation and an instance that shorten elaboration. -/

@[expose] public section

namespace QL

/-- The orthogonal complement. -/
scoped notation:1200 (priority := high) K "ᗮ" => Submodule.orthogonal K

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- Orthogonal projections exist in finite dimension. -/
instance (priority := high) Euclid.hasOrthogonalProjection (K : Submodule ℝ F) :
    K.HasOrthogonalProjection := inferInstance

end QL
