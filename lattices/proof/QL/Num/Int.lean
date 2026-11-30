/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tactic.Small

/-! # Integers: division -/

public section

namespace Int

theorem natAbs_emod_le_max (a b : ℤ) : (a % b).natAbs ≤ max a.natAbs b.natAbs := by
  obtain rfl | ne := eq_or_ne b 0
  · simp
  · have upper := Int.emod_lt a ne
    have lower := Int.emod_nonneg a ne
    omega

theorem tdiv_eq_sign_mul (a b : ℤ) : a.tdiv b = a.sign * b.sign * (a.natAbs / b.natAbs : ℕ) := by
  rw [← Int.sign_mul_natAbs (a.tdiv b), Int.sign_tdiv, Int.natAbs_tdiv]
  split_ifs with h
  · rw [Nat.div_eq_of_lt h]; simp
  · rfl

end Int
