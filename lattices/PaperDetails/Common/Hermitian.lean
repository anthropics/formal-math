/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.Common.Forms
public import Mathlib.Analysis.Complex.Basic

/-! # Hermitian forms (paper 1) -/

@[expose] public section

namespace QL

open Matrix

variable {ι : Type*} [Fintype ι] {𝕜 : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ]

/-- `G(p, p̄)` for the `ℂ`-bilinear extension of a real form `G`; the number is real if `G` is symmetric
(Definition 17.1). For a complex matrix `G`, the value of the Hermitian form. -/
def hermitianProduct : Matrix ι ι 𝕜 →+ (ι → ℂ) → ℝ where
  toFun G p := ((G.map (algebraMap 𝕜 ℂ)).sesq (starRingEnd ℂ) p p).re
  map_zero' := by ext; simp
  map_add' F G := by ext; simp [Matrix.map_add]

end QL
