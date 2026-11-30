/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Probability.Distributions.Uniform

/-! The absolute value of a residue; residues as fractions. -/

@[expose] public section

namespace QL

/-- The absolute value of the representative in `(-q/2, q/2]`. -/
def Lwe.absoluteResidue {q : ℕ} (x : ZMod q) : ℕ := x.valMinAbs.natAbs

/-- `y / N`, with coordinates in `[0, 1)`. -/
def fracVec {N : ℕ} {ι : Type} (y : ι → ZMod N) : ι → ℚ := fun i => (y i).val / N

end QL
