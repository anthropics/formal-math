/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! TRUSTED; no machine here. The canonical embedding of `K_ℝ = ℝ[X]/(Xⁿ + 1)`. -/

public section

namespace QL

/-- The image `exp (π i (2j + 1) / n)` of `ζ` under the `j`-th embedding into `ℂ`. -/
@[expose] noncomputable def cycRoot (n : ℕ) (j : Fin n) : ℂ := Complex.exp (Real.pi * Complex.I * (2 * j + 1) / n)

/-- The canonical embedding of `K_ℝ`, whose points are given by their coefficients. -/
@[expose] noncomputable def canon {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 fun j => ∑ i : Fin n, x i * cycRoot n j ^ (i : ℕ)

end QL
