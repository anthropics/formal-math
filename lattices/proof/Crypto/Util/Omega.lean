/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

/-! # A shortcut for `omega` -/

namespace Crypto

/-- `omega` asks this of every product; the search through Mathlib's instances is slow. -/
public instance (priority := high) decidableAllZero (xs : List Int) : Decidable (∀ x ∈ xs, x = 0) :=
  xs.decidableBAll _

end Crypto
