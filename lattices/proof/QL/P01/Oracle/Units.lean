/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Data.Number.Fin

/-! # A power of two that bounds the factor `D^(4 lg D + 4 lg lg 4D)` in (1.1) -/

public section

namespace QL

/-- About `4 lg² D`. -/
@[expose] def unitsExp (D : ℕ) : ℕ := 33 * D.size ^ 2 / 8 + 2 ^ 15

/-- A bound for `T(D, 1)` (`IntLat.TT_le_units`). -/
@[expose] def units (D : ℕ) : ℕ := 2 ^ unitsExp D

variable {D D' : ℕ}

theorem unitsExp_mono (h : D ≤ D') : unitsExp D ≤ unitsExp D' := by
  have := Nat.size_le_size h
  unfold unitsExp; gcongr

theorem units_mono (h : D ≤ D') : units D ≤ units D' := Nat.pow_le_pow_right two_pos (unitsExp_mono h)

theorem units_pos : 0 < units D := Nat.two_pow_pos _

theorem unitsExp_two_pow (e : ℕ) : unitsExp (2 ^ e) = 33 * (e + 1) ^ 2 / 8 + 2 ^ 15 := by rw [unitsExp, Nat.size_pow]

end QL
