/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Nat.Pow

/-! # Rounding to integers -/

public section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [FloorRing K] {x : K}

@[norm_cast] theorem Rat.natCeil_cast (q : ℚ) : ⌈(q : K)⌉₊ = ⌈q⌉₊ := by
  rw [← Int.ceil_toNat, ← Int.ceil_toNat, Rat.ceil_cast]

@[norm_cast] theorem Rat.natFloor_cast (q : ℚ) : ⌊(q : K)⌋₊ = ⌊q⌋₊ := by
  rw [← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

theorem Rat.natCeil_le_cast_add_one {q : ℚ} (h : 0 ≤ q) : (⌈q⌉₊ : K) ≤ q + 1 :=
  Rat.natCeil_cast (K := K) q ▸ (Nat.ceil_lt_add_one (mod_cast h)).le

theorem Rat.cast_lt_natFloor_add_one (q : ℚ) : (q : K) < ⌊q⌋₊ + 1 :=
  Rat.natFloor_cast (K := K) q ▸ Nat.lt_floor_add_one _

theorem Rat.cast_le_natCeil (q : ℚ) : (q : K) ≤ ⌈q⌉₊ := Rat.natCeil_cast (K := K) q ▸ Nat.le_ceil _

theorem Nat.ceil_div_le (k : ℕ) (δ : K) : ⌈k / δ⌉₊ ≤ k * ⌈1 / δ⌉₊ := by
  rw [div_eq_mul_one_div, Nat.ceil_le, Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) k.cast_nonneg

theorem abs_floor_sub_le (x : K) : |⌊x⌋ - x| ≤ 1 :=
  abs_le.2 ⟨by linarith [Int.lt_floor_add_one x], by linarith [Int.floor_le x]⟩

theorem abs_div_sub_ediv_le (m : ℤ) (n : ℕ) : |(m : K) / n - (m / n : ℤ)| ≤ 1 := by
  simpa [Int.floor_div_natCast, abs_sub_comm] using abs_floor_sub_le ((m : K) / n)

theorem exists_int_of_floor_ne {y η : K} (h : |y - x| ≤ η) (ne : ⌊y⌋ ≠ ⌊x⌋) : ∃ z : ℤ, |x - z| ≤ η := by
  rw [abs_le] at h
  rcases ne.lt_or_gt with lt | lt
  · exact ⟨⌊x⌋, abs_le.2 ⟨by linarith [Int.floor_le x], by linarith [Int.floor_lt.1 lt]⟩⟩
  · exact ⟨⌊y⌋, abs_le.2 ⟨by linarith [Int.floor_le y], by linarith [Int.floor_lt.1 lt]⟩⟩

/-! ## Rounded numbers among the real numbers -/

section
variable (q : ℚ) (a b : ℕ)

@[real_cast] theorem Rat.cast_natCeil : (⌈q⌉₊ : ℝ) = ⌈(q : ℝ)⌉₊ := by rw [Rat.natCeil_cast]
@[real_cast] theorem Rat.cast_natFloor : (⌊q⌋₊ : ℝ) = ⌊(q : ℝ)⌋₊ := by rw [Rat.natFloor_cast]
@[real_cast] theorem Rat.cast_floor : (⌊q⌋ : ℝ) = ⌊(q : ℝ)⌋ := by rw [Rat.floor_cast]

@[num HDiv.hDiv] theorem Nat.cast_div_bounds : ((a / b : ℕ) : ℝ) ≤ a / b ∧ (a / b : ℝ) < (a / b : ℕ) + 1 :=
  ⟨Nat.cast_div_le, Nat.floor_div_eq_div (K := ℝ) a b ▸ Nat.lt_floor_add_one _⟩

@[num HSub.hSub] theorem Nat.cast_sub_bounds : ((a - b : ℕ) : ℝ) ≤ a ∧ (a - b : ℝ) ≤ (a - b : ℕ) :=
  ⟨mod_cast Nat.sub_le a b, sub_le_iff_le_add.2 (mod_cast le_tsub_add)⟩

end
