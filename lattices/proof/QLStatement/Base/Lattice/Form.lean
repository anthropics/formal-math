/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic
public import QLStatement.Base.Tasks.Gram

/-! TRUSTED. Discrete Gaussians on `L = ι → ℤ` for a form that is given by its Gram matrix. -/

namespace QL

variable {ι : Type*} [Fintype ι]

/-- `ρ_S(L - c)`; so `ρ_S(L ∖ 0)` is `formMass S 0 - 1`. -/
@[expose] public noncomputable def formMass (S : Matrix ι ι ℝ) (c : ι → ℝ) : ℝ :=
  gaussianSum fun z : ι → ℤ => quad S fun i => z i - c i

/-- The distribution on `L` with probabilities proportional to `exp(-π S(z - c, z - c))`. -/
@[expose] public noncomputable def formLaw (S : Matrix ι ι ℝ) (c : ι → ℝ) : PMF (ι → ℤ) :=
  gaussianLaw fun z : ι → ℤ => quad S fun i => z i - c i

variable [DecidableEq ι]

/-- `D_{L^∨,√S,c}` of Definition 9.5: probabilities proportional to `exp(-π S⁻¹(y - c, y - c))`. -/
@[expose] public noncomputable def dualLaw (S : Matrix ι ι ℝ) (c : ι → ℝ) : PMF (ι → ℤ) := formLaw S⁻¹ c

end QL
