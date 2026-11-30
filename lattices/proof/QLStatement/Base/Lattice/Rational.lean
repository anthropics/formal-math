/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices
public import PaperDetails.Common.Saturated
public import PaperDetails.Common.Forms
public import QLStatement.Base.Math.Positive
public import Mathlib.Probability.Distributions.Uniform
public import QLStatement.Base.Number.CMData

/-! TRUSTED; no machine here. Homomorphisms and duals of lattices in `ℚ^ι`. -/

public section

namespace QL

open Matrix

namespace Pair

variable {ι : Type}

variable [Fintype ι]

/-- `𝔫 = Hom(L, N)` -/
@[expose] def nn (L N : Submodule ℤ (ι → ℚ)) : Submodule ℤ (Matrix ι ι ℚ) where
  carrier := {X | ∀ y ∈ L, X *ᵥ y ∈ N}
  zero_mem' y _ := by simp
  add_mem' ha hb y hy := by rw [add_mulVec]; exact N.add_mem (ha y hy) (hb y hy)
  smul_mem' c _ ha y hy := smul_mulVec c _ y ▸ N.smul_mem c (ha y hy)

/-- `X^♯` -/
@[expose] def sharp (S : Matrix ι ι ℚ) (X : Submodule ℤ (ι → ℚ)) : Submodule ℤ (ι → ℚ) := S.bilin.dualSubmodule X

end Pair

end QL
