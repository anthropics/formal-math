/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperDefs.Common.Lattices
public import Mathlib.Analysis.Matrix.Order

/-! TRUSTED; no machine here. Primitive vectors; preimages under the projection along a sublattice. -/

public section

namespace QL

namespace Euclid

open Submodule

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `x` is a primitive vector of `L`. -/
@[expose] def IsPrim (L : Submodule ℤ F) (x : F) : Prop := x ≠ 0 ∧ IsSaturated (ℤ ∙ x) L

/-- The preimage in `L` of a sublattice `W` of `L / M`. -/
@[expose] noncomputable def preim [FiniteDimensional ℝ F] (M L W : Submodule ℤ F) : Submodule ℤ F :=
  L ⊓ W.comap ((projAlong (M : Set F)).restrictScalars ℤ)

end Euclid

end QL
