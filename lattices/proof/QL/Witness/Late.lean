/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Witness.Basic

/-! # Properties of all large exponents -/

public section

namespace QL

variable {p : ℕ → Prop}

/-- The property holds for all exponents from a computed one on. -/
@[expose] def Late (p : ℕ → Prop) : Prop := ∃ᵈ d₀ : ℕ, ∀ d, d₀ ≤ d → p d

end QL
