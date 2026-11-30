/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Basic.ENNReal.Operations
public import QL.Tactic.Small
import Mathlib.Basic.ENNReal.Inv
import QL.Num.Rat.Denominator

/-! # Costs in `ℝ≥0∞` have one reading -/

public section

open scoped ENNReal

/-- A homomorphism keeps the order and the rational numbers. -/
instance ENNReal.subsingleton_ringHom : Subsingleton (ℝ≥0∞ →+* ℝ≥0∞) := by
  suffices ∀ (ι : ℝ≥0∞ →+* ℝ≥0∞) x, ι x = x from ⟨fun ι ι' => RingHom.ext fun x => (this ι x).trans (this ι' x).symm⟩
  intro ι x
  have mono {x y} (le : x ≤ y) : ι x ≤ ι y := by
    obtain ⟨_, rfl⟩ := exists_add_of_le le
    exact le_self_add.trans_eq (map_add ..).symm
  have rat (q : ℚ) (pos : 0 ≤ q) : ι (Real.toNNReal q) = Real.toNNReal q := by
    have whole : (Real.toNNReal q : ℝ≥0∞) * q.den = q.num.toNat := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (mod_cast pos),
        Rat.cast_eq_toNat_div pos, div_mul_cancel₀ _ (mod_cast q.den_nz)]
    refine (ENNReal.mul_left_inj (c := q.den) (by simp) (by simp)).1 ?_
    rw [whole, ← map_natCast ι q.den, ← map_mul, whole, map_natCast]
  refine le_antisymm (not_lt.1 fun lt => ?_) (not_lt.1 fun lt => ?_) <;>
    obtain ⟨q, pos, below, above⟩ := ENNReal.lt_iff_exists_rat_btwn.1 lt
  exacts [above.not_ge ((mono below.le).trans_eq (rat q pos)), below.not_ge ((rat q pos).ge.trans (mono above.le))]
