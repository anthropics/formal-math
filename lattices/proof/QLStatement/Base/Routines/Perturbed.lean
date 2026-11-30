/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Haar
public import QLStatement.Base.Routines.Lists

/-! TRUSTED; no machine here. Rational bases of perturbed Haar-random lattices. -/

public section

namespace QL.Haar

open MeasureTheory Euclid P02
open scoped Matrix.Norms.L2Operator

variable {Ω : Type} [MeasurableSpace Ω]

/-- P02 Definition 16.5; P03 Definition 4.3: the condition (Perturbed Haar) on random variables `Y`, `T`, `Θ`. -/
structure Perturbed {n : ℕ} (P : Measure Ω) (Y : Ω → Submodule ℤ (Vec (Fin n)))
    (T : Ω → Matrix (Fin n) (Fin n) ℝ) (Θ : Ω → QMat n) : Prop where
  prob : IsProbabilityMeasure P
  haar : UpToScaling P Y
  det : ∀ ω, covolume (Y ω) ∈ Set.Ioo (1 / 2 : ℝ) 2
  meas : Measurable T
  near : ∀ ω, ‖T ω - 1‖ ≤ 2⁻¹ ^ (5 * n)
  fiber : ∀ B, MeasurableSet (Θ ⁻¹' {B})
  basis : ∀ ω, IsBasis (fam (cols (Θ ω))) (linearImage (Matrix.lin (T ω)) (Y ω))

end QL.Haar
