/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Lattice
public import PaperDetails.Common.DiscreteGaussian
public import PaperDefs.Common.Lattices
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! TRUSTED; no machine here. The vocabulary of lattices and discrete Gaussians is `PaperDefs/Common/Lattices` and
`PaperDetails/Common/Lattice`; here is the rest.

The definitions are total, but they have their meaning only in the range that the papers use: widths `s > 0`, lattices
(`IsDiscreteLattice`), indices `1 ≤ j ≤ rk L`, rank at least 1 for `normalizedDet` (see `gaussLaw_spec`, `intLaw_spec`,
`lam_nd_spec`, `flat_le_iff` in `QL/Consistency/Readings`). Elsewhere the values are arbitrary (`gaussianWeight 0 y =
1`, `integerGaussianAt 0 c` is a point mass, `successiveMinimum L j = 0` for `j > rk L`, `nd ⊥ = 1`), so a
statement has to carry the range. Labels without the number of a paper are those of paper 1. -/

public section

open Module Submodule
open scoped Real ENNReal InnerProductSpace

namespace QL

/-! ## Gaussian masses and discrete Gaussians -/

section

/-- `ρ_s(ℤ - c)`. -/
@[expose] noncomputable def intMass (s c : ℝ) : ℝ := gaussianSum fun z : ℤ => (z - c) ^ 2 / s ^ 2

variable {F : Type*} [NormedAddCommGroup F]

/-- `ρ_s(L + c)`. -/
@[expose] noncomputable def rhoCoset (s : ℝ) (L : Submodule ℤ F) (c : F) : ℝ := ∑' y : L, gaussianWeight s (y + c)

/-- The discrete Gaussian `D_(L + c, s)`, as a distribution on the space. -/
@[expose] noncomputable def cosetLaw (L : Submodule ℤ F) (s : ℝ) (c : F) : PMF F :=
  (latticeGaussian L s (-c)).map fun y : L => (y : F) + c

end

namespace Euclid

/-! ## Lattices in Euclidean spaces -/

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- The orthogonal projection along the span of `S`, that is, onto the vectors orthogonal to `S`. -/
@[expose] noncomputable def projAlong {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] (S : Set F) : F →ₗ[ℝ] F := (span ℝ S)ᗮ.starProjection

end QL.Euclid
