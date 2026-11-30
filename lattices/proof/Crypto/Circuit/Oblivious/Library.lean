/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Circuit.Oblivious
public import Crypto.Lang.Lib.Vec

/-! # The library procedure that copies is oblivious

Its data may be classical or on wires; sizes and positions are classical. -/

namespace Crypto.Lang

variable {Ω Ξ Ω' Ξ' : Type} {Θ : QSig Ω Ξ} {Θ' : QSig Ω' Ξ'} {ξ : Θ.Lift Θ'} (a : Bool)

@[simp] public theorem oblivious_copy {n : ℕ} :
    (copy (n := n) : Stmt Θ _ _ _).Oblivious ξ (.cons false (.cons a .nil)) := by
  cases a <;> simp [copy]

end Crypto.Lang
