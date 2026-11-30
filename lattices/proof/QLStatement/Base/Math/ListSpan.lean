/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.LinearAlgebra.Span.Defs

/-! TRUSTED; no machine here. The span of a list. -/

public section

/-- The span of the members of a list. -/
abbrev QL.listSpan (R : Type*) {M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] (l : List M) : Submodule R M :=
  .span R {x | x ∈ l}
