/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Crypto.Machine.Text

/-! # What a classical host holds of a given program -/

public section

namespace QL

open Crypto

variable {Ω Ξ : Type}

/-- The program if it is classical, else the empty one: what a classical host may hold of a given program. -/
@[expose] def _root_.Crypto.Prog.tame (P : Prog Ω Ξ) : Prog Ω Ξ := bif P.classical then P else .nil

theorem _root_.Crypto.Prog.tame_eq {P : Prog Ω Ξ} (h : P.Classical) : P.tame = P := by rw [Prog.tame, h, Bool.cond_true]

theorem _root_.Crypto.Prog.classical_tame (P : Prog Ω Ξ) : P.tame.Classical := by
  unfold Prog.tame
  cases h : P.classical
  exacts [rfl, h]

theorem _root_.Crypto.Prog.length_tame_le (P : Prog Ω Ξ) : P.tame.length ≤ P.length := by
  unfold Prog.tame
  cases P.classical
  exacts [Nat.zero_le _, le_rfl]

end QL
