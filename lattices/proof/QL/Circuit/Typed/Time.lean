/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Circuit.Typed.Basic
public import QL.Circuit.Time.Wiring
public import QL.Data.Index.Chunks
public import QL.Data.Index.Strings
public import QL.Data.Matrix.Basic
public import QL.Data.Sizes.Unary
import QL.Circuit.Compile.Basic

/-! # The last outputs of a Boolean circuit are selected in polynomial time -/

public section

namespace QL

open Circuit

open BoolCircuit

namespace Poly

variable {Γ : Ctx} {C : Γ.ι → BoolCircuit} {n : Γ.ι → ℕ}

derive_poly right

end Poly

end QL
