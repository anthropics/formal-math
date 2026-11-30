/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.Defs

/-! Integer vectors modulo `q`. -/

@[expose] public section

namespace QL.Lwe

variable {κ : Type}

/-- An integer vector modulo `q`. -/
def residueOf (q : ℕ) (z : κ → ℤ) : κ → ZMod q := fun j => z j

end QL.Lwe
