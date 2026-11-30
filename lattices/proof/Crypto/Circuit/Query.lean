/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Sound
import Batteries.Data.BitVec.Lemmas

/-! # The operator of a coherent query -/

namespace Crypto.Lang

open Matrix Quantum Crypto.Comp

variable {a b : ℕ}

namespace Operator

/-- `|x⟩|y⟩ ↦ |x⟩|y ⊕ f x⟩` -/
public abbrev query (f : BitVec a → BitVec b) : Operator [.block a b] :=
  funMatrix fun q => ((Shape.block a b).query f q.1, q.2)

end Operator

end Crypto.Lang
