/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Probability

/-! Discrete Gaussians on `ℤ` and on lattices. -/

@[expose] public section

open scoped Real

namespace QL

variable {α : Type*}

/-- The distribution with probabilities proportional to `exp(-π q x)`; a point mass if the series diverges. -/
@[irreducible] noncomputable def gaussianLaw [Nonempty α] (q : α → ℝ) : PMF α :=
  .weighted fun x => .ofReal (Real.exp (-π * q x))

/-- The discrete Gaussian `D_{ℤ,s}`, with probabilities proportional to `exp(-π z²/s²)`, `s > 0`. -/
noncomputable def integerGaussian (s : ℝ) : PMF ℤ :=
  .weighted (fun z => .ofReal (Real.exp (-π * (z ^ 2 / s ^ 2)))) 0

variable {F : Type*} [NormedAddCommGroup F]

/-- The discrete Gaussian `D_{L,s,c}` on `L`, with probabilities proportional to `ρ_s(y - c)`. -/
noncomputable def latticeGaussian (L : Submodule ℤ F) (s : ℝ) (c : F) : PMF L :=
  gaussianLaw fun y : L => ‖(y : F) - c‖ ^ 2 / s ^ 2

/-- The discrete Gaussian `D_{ℤ,s,c}`, with probabilities proportional to `exp(-π (z - c)²/s²)`, `s > 0`. -/
noncomputable def integerGaussianAt (s c : ℝ) : PMF ℤ :=
  .weighted (fun z => .ofReal (Real.exp (-π * ((z - c) ^ 2 / s ^ 2)))) 0

end QL
