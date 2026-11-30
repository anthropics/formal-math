/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Tasks.Linear

/-! TRUSTED. Subgroups of `ι → ℤ` and of `ι → ℚ`. -/

public section

namespace QL

variable {ι : Type}

/-- A sublattice of `ι → ℤ` as a subgroup of `ι → ℚ`. -/
@[expose] def Pair.ratL (P : Submodule ℤ (ι → ℤ)) : Submodule ℤ (ι → ℚ) := P.map ((Algebra.linearMap ℤ ℚ).compLeft ι)

/-- The integer vectors that lie in `P`. -/
@[expose] def Sharp.toInt (P : Submodule ℤ (ι → ℚ)) : Submodule ℤ (ι → ℤ) where
  carrier := {u | ratV u ∈ P}
  zero_mem' := (P.comap ((Algebra.linearMap ℤ ℚ).compLeft ι)).zero_mem
  add_mem' := (P.comap ((Algebra.linearMap ℤ ℚ).compLeft ι)).add_mem
  smul_mem' c _ := (P.comap ((Algebra.linearMap ℤ ℚ).compLeft ι)).smul_mem c

end QL
