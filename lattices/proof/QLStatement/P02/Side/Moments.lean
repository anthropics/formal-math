/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Smoothing

/-! TRUSTED; no machine here. Paper 2, Overview: the matrix of second moments that the claims of `QL/P02/Side/Outline`
read. -/

public section

namespace QL.P02

open Matrix Real MeasureTheory

/-- P02 Overview, «Informal description of the method»: the matrix `G = 2π E[Φ(g) (g gᵀ - E g gᵀ)]`. -/
@[expose] noncomputable def momentMat {Ω ι : Type} [MeasurableSpace Ω] (μ : Measure Ω) (Φ : Ω → ℝ)
    (g : Ω → EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  (2 * π) • meanMat μ fun w =>
    Φ w • (vecMulVec (g w).ofLp (g w).ofLp - meanMat μ fun w => vecMulVec (g w).ofLp (g w).ofLp)

end QL.P02
