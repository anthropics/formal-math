/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Gram-Schmidt norms; size-reduced bases. -/

@[expose] public section

namespace QL.Euclid

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k : ℕ}

/-- The norm `‖b̃_i‖` of the `i`-th Gram-Schmidt vector. -/
noncomputable abbrev gramSchmidtNorm (b : Fin k → F) (i : Fin k) : ℝ := ‖InnerProductSpace.gramSchmidt ℝ b i‖

/-- `‖B̃‖`, the largest Gram-Schmidt norm; `0` for the empty family. -/
noncomputable def maxGramSchmidtNorm (b : Fin k → F) : ℝ := ⨆ i, gramSchmidtNorm b i

open InnerProductSpace (gramSchmidt) in
open scoped InnerProductSpace in
/-- Size-reduced: the Gram-Schmidt coefficients satisfy `|μ_ij| ≤ 1/2`. -/
def SizeReduced (b : Fin k → F) : Prop :=
  ∀ i j, j < i → |⟪b i, gramSchmidt ℝ b j⟫_ℝ| ≤ 1 / 2 * gramSchmidtNorm b j ^ 2

end QL.Euclid

namespace QL.Common

export Euclid (maxGramSchmidtNorm)

end QL.Common
