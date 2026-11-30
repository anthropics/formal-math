/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Orthogonal
public import PaperDetails.Common.Forms
public import PaperDetails.Common.Spans
public import PaperDefs.Common.Lattices
public import Mathlib.Probability.Distributions.Uniform
public import PaperDetails.Common.GramSchmidt

/-! Full sets of independent vectors; the smoothing parameter of `ℤ`; hyperplane sections, annihilators and dual bases;
size- and Siegel-reduced families; the sublattices `X^{≤ λ}`. -/

@[expose] public section

open Module Submodule
open scoped Real ENNReal InnerProductSpace

/-- `v` consists of `rk L` linearly independent vectors of `L`. -/
structure QL.IsFull {E : Type} [AddCommGroup E] [Module ℝ E] {k : ℕ} (L : Submodule ℤ E) (v : Fin k → E) : Prop where
  indep : LinearIndependent ℝ v
  mem : ∀ i, v i ∈ L
  card : k = latticeRank L

namespace QL.Euclid

open InnerProductSpace (gramSchmidt)

/-- The smoothing parameter `η_ε(ℤ)`. -/
noncomputable def _root_.QL.integerSmoothing (ε : ℝ) : ℝ := smoothingParameter ε (span ℤ {(1 : ℝ)})

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}

/-- `L ∩ y^⊥` -/
noncomputable def hyper (L : Submodule ℤ F) (y : F) : Submodule ℤ F := L ⊓ (ℝ ∙ y)ᗮ.restrictScalars ℤ

/-- The annihilator `M^⊥` of `M` in `L^*`. -/
noncomputable def ann (L M : Submodule ℤ F) : Submodule ℤ F := dual L ⊓ (linearSpan M)ᗮ.restrictScalars ℤ

/-- The dual basis of `v` in its span: `∑ i, G⁻¹ i j • v i`, for the Gram matrix `G` of `v`. -/
noncomputable abbrev dualFamily (v : Fin k → F) : Fin k → F := LinearMap.BilinForm.dualFamily (innerₗ F) v

/-- Siegel-reduced: size-reduced, with Siegel's condition `‖b̃_i‖² ≤ 2 ‖b̃_(i+1)‖²`, which Lovász's condition with the
parameter `3/4` implies. -/
structure IsSiegelReduced (b : Fin k → F) : Prop where
  size : SizeReduced b
  siegel : ∀ i j : Fin k, (j : ℕ) = i + 1 → ‖gramSchmidt ℝ b i‖ ^ 2 ≤ 2 * ‖gramSchmidt ℝ b j‖ ^ 2

/-- `nd_min X` with the value `∞` for `X = 0` (paper 1, Definition 11.1). -/
noncomputable def extendedMinNormalizedDet (X : Submodule ℤ F) : ℝ≥0∞ :=
  ⨅ W, ⨅ (_ : W ≤ X ∧ W ≠ ⊥), ENNReal.ofReal (normalizedDet W)

variable [FiniteDimensional ℝ F]

/-- `W` is `X^{≤ λ}`: a saturated sublattice with `nd_max W ≤ λ < nd_min (X / W)`, for `λ > 0`. -/
def IsBelow (X : Submodule ℤ F) (l : ℝ) (W : Submodule ℤ F) : Prop :=
  IsSaturated W X ∧ determinantSmoothing W ≤ l ∧ .ofReal l < extendedMinNormalizedDet (quotientLattice W X)

end QL.Euclid
