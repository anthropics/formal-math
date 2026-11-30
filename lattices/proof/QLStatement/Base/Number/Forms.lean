/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Saturated
public import PaperDefs.Common.Lattices
public import QLStatement.Base.Math.Positive
public import PaperDetails.Common.Hermitian
public import PaperDetails.Common.Gram

/-! TRUSTED. No machine here. Real forms at one place (paper 1, Definitions 17.1, 19.4). -/

public section

namespace QL

open Matrix

variable {ι : Type*} [Fintype ι]

/-- `u(p)`: the `ℂ`-linear extension of the functional `u` at `p` (Definition 17.1). -/
@[expose] noncomputable def complexValue : (ι → ℝ) →ₗ[ℝ] (ι → ℂ) → ℂ where
  toFun u p := castVec (algebraMap ℝ ℂ) u ⬝ᵥ p
  map_add' u w := by ext; simp
  map_smul' c u := by ext; simp [castVec, dotProduct, Finset.mul_sum, mul_assoc]

/-- `‖u‖_Z`, the supremum of `|u(p)|` over `Z`; for a finite set the maximum (Definition 17.1). -/
@[expose] noncomputable def supFun (Z : Set (ι → ℂ)) (u : ι → ℝ) : ℝ := ⨆ p : Z, ‖complexValue u p‖

/-- `F(p, p')` for the `ℂ`-bilinear extension of the real form `F` (Definition 17.1). -/
@[expose] noncomputable def complexBilin : Matrix ι ι ℝ →ₗ[ℝ] (ι → ℂ) → (ι → ℂ) → ℂ where
  toFun F p p' := (F.map (algebraMap ℝ ℂ)).bilin p p'
  map_add' F G := by ext; simp [Matrix.map_add]
  map_smul' c F := by ext; simp [sesq, castVec, dotProduct, mulVec, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- `‖G‖_Z`, the supremum of `G(p, p̄)` over `Z` (Definition 17.1). -/
@[expose] noncomputable def supForm (Z : Set (ι → ℂ)) (G : Matrix ι ι ℝ) : ℝ := ⨆ p : Z, hermitianProduct G p

/-- `‖F‖ ≤ ρ` for the operator norm of the bilinear form `F` on the space with the metric `T` (Definition 19.4). -/
@[expose] def NormLe (T F : Matrix ι ι ℝ) (ρ : ℝ) : Prop :=
  ∀ x y, |F.bilin x y| ≤ ρ * √(quad T x) * √(quad T y)

end QL
