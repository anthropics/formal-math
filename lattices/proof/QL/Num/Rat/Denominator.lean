/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import QL.Tactic.Small
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.Ring.RingNF

/-! # Denominators -/

public section

namespace Rat

theorem divInt_eq_mkRat (a b : ℤ) : Rat.divInt a b = mkRat (a * b.sign) b.natAbs := by
  rw [Rat.mkRat_eq_div, Rat.divInt_eq_div]
  rcases lt_trichotomy b 0 with h | rfl | h
  · simp [Int.sign_eq_neg_one_of_neg h, abs_of_neg h, neg_div, div_neg]
  · simp
  · simp [Int.sign_eq_one_of_pos h, abs_of_pos h]

theorem cast_eq_toNat_div {K : Type*} [DivisionRing K] {q : ℚ} (h : 0 ≤ q) :
    (q : K) = (q.num.toNat : ℕ) / (q.den : ℕ) := by
  rw [Rat.cast_def, ← Int.cast_natCast q.num.toNat, Int.toNat_of_nonneg (Rat.num_nonneg.2 h)]

theorem exists_int_mul_iff {d : ℕ} {q : ℚ} : (∃ z : ℤ, d * q = z) ↔ q.den ∣ d := by
  refine ⟨fun ⟨z, h⟩ => ?_, fun ⟨c, h⟩ => ⟨q.num * c, by rw [h]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩⟩
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  have e : q = Rat.divInt z d := by
    rw [Rat.divInt_eq_div, ← h, Int.cast_natCast, mul_div_cancel_left₀ _ (mod_cast hd.ne')]
  rw [e]
  exact_mod_cast Rat.den_dvd z d

theorem den_le_of_mul_eq {q : ℚ} {d : ℕ} {z : ℤ} (hd : 0 < d) (h : d * q = z) : q.den ≤ d :=
  Nat.le_of_dvd hd (exists_int_mul_iff.1 ⟨z, h⟩)

theorem abs_eq_natAbs_div (q : ℚ) : |q| = q.num.natAbs / q.den := by
  rw [abs_def, divInt_eq_div, Int.cast_natCast, Int.cast_natCast]

end Rat

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {x : K}

theorem one_le_abs_intCast {z : ℤ} (h : z ≠ 0) : (1 : K) ≤ |(z : K)| := mod_cast Int.one_le_abs h

/-- A number other than zero is at least the inverse of a denominator. -/
theorem inv_le_abs_of_mul_eq_intCast {d : K} {z : ℤ} (hd : 0 < d) (hx : x ≠ 0) (h : d * x = z) : d⁻¹ ≤ |x| := by
  rw [inv_le_iff_one_le_mul₀' hd, ← abs_of_pos hd, ← abs_mul, h]
  exact one_le_abs_intCast (Int.cast_ne_zero.1 (h ▸ mul_ne_zero hd.ne' hx))

theorem inv_le_of_mul_int {d : K} (hd : 0 < d) (hx : 0 < x) (int : ∃ z : ℤ, d * x = z) : d⁻¹ ≤ x :=
  have ⟨_, h⟩ := int
  (inv_le_abs_of_mul_eq_intCast hd hx.ne' h).trans_eq (abs_of_pos hx)

theorem Rat.inv_den_le_abs {q : ℚ} (h : q ≠ 0) : (q.den : K)⁻¹ ≤ |(q : K)| :=
  inv_le_abs_of_mul_eq_intCast (mod_cast q.pos) (mod_cast h) (mod_cast q.den_mul_eq_num)
