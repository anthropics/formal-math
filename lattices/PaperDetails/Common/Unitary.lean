/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! Unitary matrices by one equation; for square matrices it is membership in `Matrix.unitaryGroup`
(`Matrix.mem_unitaryGroup_iff'`). -/

@[expose] public section

namespace QL

open Matrix

namespace Ket

variable {A : Type} [Fintype A]

/-- `U` is unitary. -/
abbrev IsUnitary [DecidableEq A] (U : Matrix A A ℂ) : Prop := Uᴴ * U = 1

end Ket

end QL
