/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PaperDefs.Common.Probability

/-! The continuous Gaussian of a Euclidean space; Gaussian noise modulo one. -/

@[expose] public section

namespace QL

open MeasureTheory ProbabilityTheory Real

variable (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] (s : ℝ)

/-- The Gaussian of width `s`: coordinates are independent, centered and normal with the deviation `s / √(2π)`. For
`s > 0` the density is `exp(-π ‖x‖² / s²) / s^n` in dimension `n`; on `ℝ` this is `realGaussian s`. -/
noncomputable def gaussianMeasure : Measure F := (stdGaussian F).map ((s / √(2 * π)) • ·)

end QL

namespace QL.Lwe

open MeasureTheory Common

/-- `𝕋 = ℝ/ℤ` -/
abbrev Torus : Type := UnitAddCircle

/-- `Ψ_α`: a Gaussian of width `α` (standard deviation `α/√(2π)`) modulo one. -/
noncomputable def torusNoise (α : ℝ) : Measure Torus := (realGaussian α).map (↑)

end QL.Lwe
