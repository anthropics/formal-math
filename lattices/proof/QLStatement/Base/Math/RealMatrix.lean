/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Forms
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.InnerProductSpace.Positive

/-! TRUSTED; no machine here. Real matrices as maps of Euclidean spaces. -/

public section

namespace Matrix

variable {ι κ : Type*}

/-- A matrix as a linear map of Euclidean spaces. -/
noncomputable abbrev lin [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι :=
  toEuclideanLin A

/-- A matrix as an operator between Euclidean spaces; `‖op A‖` is the operator norm. -/
@[expose] noncomputable def op {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] :
    Matrix ι κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  toEuclideanLin.trans LinearMap.toContinuousLinearMap

/-- A matrix as a vector, with the Frobenius norm. -/
@[expose] def _root_.QL.matVec : Matrix ι κ ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (ι × κ) :=
  ofPairs.symm ≪≫ₗ (WithLp.linearEquiv 2 ℝ _).symm

variable [Fintype ι] [Fintype κ]

/-- The Frobenius norm. -/
noncomputable abbrev frob (A : Matrix ι κ ℝ) : ℝ := ‖QL.matVec A‖

/-- The orthogonal projector onto a subspace. -/
noncomputable abbrev projOn {ι : Type} [Fintype ι] (U : Submodule ℝ (EuclideanSpace ℝ ι)) : Matrix ι ι ℝ :=
  QL.projOf (U.comap (WithLp.linearEquiv 2 ℝ _).symm.toLinearMap)

end Matrix
