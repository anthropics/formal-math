/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic
public import QLStatement.Base.Math.Measure
public import QLStatement.Base.Math.Operator

/-! TRUSTED; no machine here. Gaussians whose squared width is an operator. -/

public noncomputable section

namespace QL

open Operator

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `ρ_X(y) = exp(-π yᵀ X⁻¹ y)` (P04 Section 2.1). -/
@[expose] def rhoOp (X : Op V) (y : V) : ℝ := Real.exp (-Real.pi * qf (inv X) y)

/-- `ρ_X(L + c)` -/
@[expose] def rhoOpCoset (X : Op V) (L : Submodule ℤ V) (c : V) : ℝ := ∑' v : L, rhoOp X (v + c)

/-- The discrete Gaussian `D_{L,√X,c}` on `L` with center `c`. -/
@[expose] def latticeLawOp (L : Submodule ℤ V) (X : Op V) (c : V) : PMF L := gaussianLaw fun y : L => qf (inv X) (y - c)

/-- The mass `∑ exp(-π ⟪w, X w⟫)` of the nonzero vectors of the dual lattice. -/
@[expose] def flatOp (L : Submodule ℤ V) (X : Op V) : ℝ :=
  gaussianSum fun w : ((Euclid.dual L : Set V) \ {0} : Set V) => qf X w

/-- The centered Gaussian measure with covariance `X / (2π)`, for `X ⪰ 0` (see `charFun_normal`). -/
@[expose] def normal [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (X : Op V) : MeasureTheory.Measure V :=
  (gaussianMeasure V 1).map (CFC.sqrt X : Op V)

end QL
