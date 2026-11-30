/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import PaperDetails.Common.GaussianMeasure

/-! Paper 3: measures on the torus `ℝⁿ/L`. It carries the quotient σ-algebra, which is its Borel σ-algebra. -/

@[expose] public section

namespace QL.P03

open MeasureTheory

variable {n : ℕ}

/-- The torus `ℝⁿ/L`. -/
abbrev QuotientTorus (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) : Type := EuclideanSpace ℝ (Fin n) ⧸ L.toAddSubgroup

/-- `L` is a lattice of rank `n` in `ℝⁿ`, and `dz` is the Haar probability measure of `ℝⁿ/L`. -/
def IsLatticeWithHaar (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (dz : Measure (QuotientTorus L)) : Prop :=
  Euclid.IsDiscreteLattice L ∧ linearSpan L = ⊤ ∧ IsProbabilityMeasure dz ∧ dz.IsAddLeftInvariant

/-- The image of `ν_τ` in `ℝⁿ/L`. -/
noncomputable def torusGaussian (L : Submodule ℤ (EuclideanSpace ℝ (Fin n))) (τ : ℝ) : Measure (QuotientTorus L) :=
  (gaussianMeasure (EuclideanSpace ℝ (Fin n)) τ).map (↑)

end QL.P03
