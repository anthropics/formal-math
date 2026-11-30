/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Rat.Floor
public import PaperDetails.Common.Logarithm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.Height.NumberField
import QL.Num.Rat.Denominator
import QL.Num.Round.Powers

/-! # The height of a rational number

Unlike a bound on a common denominator and on the absolute value, a bound on the height is kept by inversion. -/

public section

namespace QL

open Height

/-- The height, the maximum of the numerator and the denominator, is at most `2^m`. -/
structure LogHeightLE (m : ℕ) (q : ℚ) : Prop where
  num : q.num.natAbs ≤ 2 ^ m
  den : q.den ≤ 2 ^ m

namespace LogHeightLE

variable {m n : ℕ} {p q : ℚ}

private theorem iff : LogHeightLE m q ↔ mulHeight₁ q ≤ 2 ^ m := by
  rw [Rat.mulHeight₁_eq_max]
  norm_cast
  exact ⟨fun h => max_le h.num h.den, fun h => ⟨le_of_max_le_left h, le_of_max_le_right h⟩⟩

private theorem totalWeight_rat : totalWeight ℚ = 1 := by simp [NumberField.totalWeight_eq_finrank]

@[gcongr] theorem mono (h : LogHeightLE m q) (le : m ≤ n) : LogHeightLE n q :=
  iff.2 ((iff.1 h).trans (pow_le_pow_right₀ one_le_two le))

theorem intCast {z : ℤ} (h : z.natAbs ≤ 2 ^ m) : LogHeightLE m z := ⟨h, Nat.one_le_two_pow⟩

theorem neg (h : LogHeightLE m q) : LogHeightLE m (-q) := by rwa [iff, mulHeight₁_neg, ← iff]

theorem inv (h : LogHeightLE m q) : LogHeightLE m q⁻¹ := by rwa [iff, mulHeight₁_inv, ← iff]

theorem mul (h : LogHeightLE m p) (h' : LogHeightLE n q) : LogHeightLE (m + n) (p * q) := by
  grw [iff, mulHeight₁_mul_le, iff.1 h, iff.1 h', pow_add]

theorem add (h : LogHeightLE m p) (h' : LogHeightLE n q) : LogHeightLE (m + n + 1) (p + q) := by
  grw [iff, mulHeight₁_add_le, totalWeight_rat, iff.1 h, iff.1 h']
  exact le_of_eq (by ring)

theorem pow (h : LogHeightLE m q) (n : ℕ) : LogHeightLE (n * m) (q ^ n) := by
  grw [iff, mulHeight₁_pow, iff.1 h, pow_mul']

theorem sum {ι : Type*} {s : Finset ι} {f : ι → ℚ} (h : ∀ j ∈ s, LogHeightLE m (f j)) :
    LogHeightLE (s.card * (m + 1)) (∑ j ∈ s, f j) := by
  obtain rfl | ne := s.eq_empty_or_nonempty
  · exact intCast (z := 0) (by simp)
  grw [iff, mulHeight₁_sum_le ne, totalWeight_rat, pow_one, Nat.cast_le_two_pow,
    Finset.prod_le_prod₀ (fun _ _ => (mulHeight₁_pos _).le) fun j hj => iff.1 (h j hj), Finset.prod_const]
  exact le_of_eq (by ring)

theorem of_abs_le (den : q.den ≤ 2 ^ m) (h : |q| ≤ 2 ^ n) : LogHeightLE (m + n) q := by
  refine ⟨?_, den.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..))⟩
  have num : (q.num.natAbs : ℚ) = q.den * |q| := by
    rw [Rat.abs_eq_natAbs_div, mul_div_cancel₀ _ (mod_cast q.den_nz)]
  rw [← Nat.cast_le (α := ℚ), num]
  push_cast
  rw [pow_add]
  gcongr
  exact_mod_cast den

theorem abs_le (h : LogHeightLE m q) : |q| ≤ 2 ^ m := by
  rw [Rat.abs_eq_natAbs_div]
  exact (div_le_self (by positivity) (mod_cast q.pos)).trans (mod_cast h.num)

theorem floor (h : LogHeightLE m q) : LogHeightLE m ⌊q⌋ := by
  obtain ⟨lower, upper⟩ := _root_.abs_le.1 h.abs_le
  have floor_ge : -2 ^ m ≤ ⌊q⌋ := Int.le_floor.2 (by simpa using lower)
  have floor_le : ⌊q⌋ ≤ 2 ^ m := Int.cast_le (R := ℚ).1 ((Int.floor_le q).trans (by simpa using upper))
  exact intCast (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (_root_.abs_le.2 ⟨floor_ge, floor_le⟩)))

theorem ceilLog_le (h : LogHeightLE m q) : ceilLog q ≤ m := ceilLog_le_iff.2 (le_of_abs_le h.abs_le)

theorem log_le (h : LogHeightLE m q) (b : ℕ) : Nat.log b ⌊q⌋₊ ≤ m :=
  calc Nat.log b ⌊q⌋₊ ≤ Nat.clog b ⌈q⌉₊ := (Nat.log_mono_right (Nat.floor_le_ceil q)).trans (Nat.log_le_clog ..)
    _ ≤ Nat.clog 2 ⌈q⌉₊ := (le_or_gt b 1).elim (by simp [Nat.clog_of_left_le_one ·]) (Nat.clog_anti_left one_lt_two)
    _ ≤ m := ceilLog_eq q ▸ h.ceilLog_le

end LogHeightLE

end QL
