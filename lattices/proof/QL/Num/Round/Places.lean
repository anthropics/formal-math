/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Round.Floor
public import QLStatement.Base.Math.Places
import QL.Num.Field.Half

/-! # Rounding to binary places -/

public section

namespace QL

variable {K : Type*} [Field K] [LinearOrder K] [FloorRing K] {p : ℕ} {x y : K}

/-- The numerator of `toPlaces p x`. -/
@[expose] def scaled (p : ℕ) (x : K) : ℤ := ⌊x * 2 ^ p⌋

theorem toPlaces_eq (p : ℕ) (x : K) : toPlaces p x = scaled p x / 2 ^ p := rfl

variable [IsStrictOrderedRing K]

@[norm_cast] theorem scaled_ratCast (p : ℕ) (q : ℚ) : scaled p (q : K) = scaled p q := by
  rw [scaled, scaled, ← Rat.floor_cast (α := K)]
  simp

@[norm_cast] theorem cast_toPlaces (p : ℕ) (q : ℚ) : (toPlaces p q : ℚ) = toPlaces p (q : K) := by
  simp [toPlaces_eq, scaled_ratCast]

theorem toPlaces_le (p : ℕ) (x : K) : toPlaces p x ≤ x := (div_le_iff₀ (by positivity)).2 (Int.floor_le _)

theorem lt_toPlaces_add (p : ℕ) (x : K) : x < toPlaces p x + 2⁻¹ ^ p := by
  rw [toPlaces, inv_pow, ← one_div, ← add_div, lt_div_iff₀ (by positivity)]
  exact Int.lt_floor_add_one _

theorem abs_toPlaces_sub_le (p : ℕ) (x : K) : |toPlaces p x - x| ≤ 2⁻¹ ^ p :=
  abs_le.2 ⟨by linarith [lt_toPlaces_add p x], (sub_nonpos.2 (toPlaces_le p x)).trans (by positivity)⟩

/-- An approximation is rounded. -/
theorem abs_toPlaces_succ_sub_le (h : |x - y| ≤ 2⁻¹ ^ (p + 1)) : |toPlaces (p + 1) x - y| ≤ 2⁻¹ ^ p :=
  abs_sub_le_half_pow (abs_toPlaces_sub_le ..) h

theorem nearPlaces_eq (p : ℕ) (x : K) : nearPlaces p x = round (2 ^ p * x) / 2 ^ p := by
  rw [nearPlaces, toPlaces, round_eq]
  congr 3
  simp [field]
  ring

theorem abs_nearPlaces_sub_le (p : ℕ) (x : K) : |nearPlaces p x - x| ≤ 2⁻¹ ^ (p + 1) := by
  rw [nearPlaces, abs_le]
  constructor <;> linarith [half_pow_succ_add (K := K) p, lt_toPlaces_add p (x + 2⁻¹ ^ (p + 1)),
    toPlaces_le p (x + 2⁻¹ ^ (p + 1))]

end QL
