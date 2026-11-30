/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Size
public import QL.Tactic.Small

/-! # Quasi-polynomial numbers -/

public section

namespace QL

/-- A number of the size `2 ^ (log² 2D)`. Its powers bound `D ^ (4 lg D + 4 lg lg 4D)`. -/
@[expose] def quasi (D : ℕ) : ℕ := 2 ^ (D.size + 1) ^ 2

theorem quasi_mono {D D' : ℕ} (h : D ≤ D') : quasi D ≤ quasi D' :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.size_le_size h)) 2)

end QL
