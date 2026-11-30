/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import PaperDetails.Common.GaussianMeasure

/-! TRUSTED; no machine here. Beyond `PaperDetails/Common/GaussianMeasure`: the volume of the unit ball, cones over sets
of matrices.

Mathlib's image `μ.map f` of a nonzero measure under a map that is not almost everywhere measurable is a point mass. So
a statement that reads an image has its meaning only for measurable maps, and "the image is a probability measure" does
not show that the map is measurable. -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Real

/-- The volume `ω_d` of the unit ball of `ℝ^d`. -/
@[expose] noncomputable def ballVol (d : ℕ) : ℝ := volume.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1)

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] (s : ℝ)

instance : IsGaussian (gaussianMeasure F s) := isGaussian_map (ContinuousLinearMap.lsmul ℝ ℝ (s / √(2 * π)))

end QL

namespace QL.Haar

open Matrix MeasureTheory

variable {n : ℕ}

/-- The cone `{u B : B ∈ S, 0 ≤ u ≤ 1}`. -/
@[expose] def cone (S : Set (SL n)) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ B ∈ S, A = u • B.1}

end QL.Haar
