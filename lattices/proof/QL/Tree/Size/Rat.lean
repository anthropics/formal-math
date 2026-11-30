/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Size.Int
import QL.Num.Rat.Denominator
import QL.Num.Round.Floor

/-! # The sizes of rational numbers -/

public section

namespace QL

/-! ## From the length to the value and back -/

theorem leafCount_rat (q : ℚ) : leafCount q = leafCount q.num + leafCount q.den := rfl

theorem natAbs_num_lt_two_pow_leafCount (q : ℚ) : q.num.natAbs < 2 ^ leafCount q :=
  (natAbs_lt_two_pow_leafCount _).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_right ..))

theorem den_lt_two_pow_leafCount (q : ℚ) : q.den < 2 ^ leafCount q :=
  (lt_two_pow_leafCount _).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))

theorem rat_abs_lt_two_pow_leafCount (q : ℚ) : |q| < 2 ^ leafCount q :=
  calc |q| = q.num.natAbs / q.den := Rat.abs_eq_natAbs_div q
    _ ≤ q.num.natAbs := div_le_self (by positivity) (mod_cast q.pos)
    _ < 2 ^ leafCount q := mod_cast natAbs_num_lt_two_pow_leafCount q

theorem num_le_of_leafCount {x : ℚ} {b : ℕ} (h : leafCount x ≤ b) : x.num.natAbs ≤ 2 ^ b :=
  (natAbs_num_lt_two_pow_leafCount x).le.trans (Nat.pow_le_pow_right two_pos h)

theorem den_le_of_leafCount {x : ℚ} {b : ℕ} (h : leafCount x ≤ b) : x.den ≤ 2 ^ b :=
  (den_lt_two_pow_leafCount x).le.trans (Nat.pow_le_pow_right two_pos h)

theorem rat_abs_le_of_leafCount {x : ℚ} {b : ℕ} (h : leafCount x ≤ b) : |x| ≤ 2 ^ b :=
  (rat_abs_lt_two_pow_leafCount x).le.trans (pow_le_pow_right₀ one_le_two h)

theorem inv_two_pow_leafCount_lt_abs {q : ℚ} (h : q ≠ 0) : (2 ^ leafCount q)⁻¹ < |q| := by
  have one_le_num : (1 : ℚ) ≤ q.num.natAbs := mod_cast Int.natAbs_pos.2 (Rat.num_ne_zero.2 h)
  calc ((2 : ℚ) ^ leafCount q)⁻¹ < (q.den : ℚ)⁻¹ :=
        inv_strictAnti₀ (mod_cast q.pos) (mod_cast den_lt_two_pow_leafCount q)
    _ = 1 / q.den := (one_div _).symm
    _ ≤ q.num.natAbs / q.den := by gcongr
    _ = |q| := (Rat.abs_eq_natAbs_div q).symm

section
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {q : ℚ} {b : ℕ}

theorem le_two_pow_leafCount (q : ℚ) : (q : K) ≤ 2 ^ leafCount q := by
  exact_mod_cast (le_abs_self q).trans (rat_abs_lt_two_pow_leafCount q).le

theorem cast_abs_le_of_leafCount (h : leafCount q ≤ b) : |(q : K)| ≤ 2 ^ b := mod_cast rat_abs_le_of_leafCount h

theorem inv_two_pow_le_of_leafCount (pos : 0 < q) (h : leafCount q ≤ b) : (2 ^ b : K)⁻¹ ≤ q := by
  have lower : ((2 : ℚ) ^ b)⁻¹ ≤ q := (inv_anti₀ (by positivity) (pow_le_pow_right₀ one_le_two h)).trans
    ((inv_two_pow_leafCount_lt_abs pos.ne').le.trans_eq (abs_of_pos pos))
  simpa using (Rat.cast_le (K := K)).2 lower

theorem inv_le_two_pow_of_leafCount (pos : 0 < q) (h : leafCount q ≤ b) : (q : K)⁻¹ ≤ 2 ^ b :=
  inv_le_of_inv_le₀ (by positivity) (inv_two_pow_le_of_leafCount pos h)

end

theorem leafCount_rat_le_size (q : ℚ) : leafCount q ≤ 2 * q.num.natAbs.size + 2 * q.den.size + 4 :=
  (Nat.add_le_add (leafCount_int_le_size q.num) (leafCount_nat_le q.den)).trans_eq (by omega)

theorem size_add_size_le (q : ℚ) : q.num.natAbs.size + q.den.size + 3 ≤ leafCount q :=
  le_of_eq_of_le (by omega) (Nat.add_le_add (size_natAbs_add_two_le q.num) (size_lt_leafCount q.den))

theorem five_le_leafCount (q : ℚ) : 5 ≤ leafCount q := by
  obtain one | two := (Nat.succ_le_of_lt q.den_pos).eq_or_lt
  · exact (leafCount_rat q).ge.trans' (one ▸ Nat.add_le_add_right (le_add_self.trans (size_natAbs_add_two_le _)) 3)
  · have := size_add_size_le q
    have := Nat.lt_size.2 (show 2 ^ 1 ≤ q.den from two)
    omega

theorem leafCount_rat_le_of_le {q : ℚ} {j k : ℕ} (hd : q.den ≤ 2 ^ j) (h : |q| ≤ 2 ^ k) :
    leafCount q ≤ 4 * j + 2 * k + 8 := by
  rw [Rat.abs_eq_natAbs_div, div_le_iff₀ (mod_cast q.pos)] at h
  have num_le : q.num.natAbs ≤ 2 ^ (k + j) :=
    calc q.num.natAbs ≤ 2 ^ k * q.den := mod_cast h
      _ ≤ 2 ^ k * 2 ^ j := by gcongr
      _ = 2 ^ (k + j) := (pow_add ..).symm
  calc leafCount q ≤ leafCount q.num.natAbs + 2 + leafCount q.den := Nat.add_le_add_right (leafCount_int_le q.num) _
    _ ≤ 2 * (k + j) + 3 + 2 + (2 * j + 3) := by gcongr <;> apply leafCount_nat_le_of_le <;> assumption
    _ = 4 * j + 2 * k + 8 := by ring

/-! ## The length of the result of an operation -/

theorem leafCount_intCast (z : ℤ) : leafCount (z : ℚ) = leafCount z + 3 := by
  rw [leafCount_rat, Rat.num_intCast, Rat.den_intCast]
  rfl

theorem leafCount_mkRat_le (z : ℤ) (n : ℕ) : leafCount (mkRat z n) ≤ 2 * z.natAbs.size + 2 * n.size + 5 := by
  obtain rfl | h := eq_or_ne n 0
  · rw [Rat.mkRat_zero]
    exact Nat.le_add_left 5 _
  have num_le : (mkRat z n).num.natAbs ≤ z.natAbs := by
    rw [Rat.num_mkRat, ite_eq_right h]
    exact Int.natAbs_ediv_le_natAbs ..
  have den_le : (mkRat z n).den ≤ n := by
    rw [Rat.den_mkRat, ite_eq_right h]
    exact Nat.div_le_self ..
  refine (leafCount_rat_le_size _).trans ?_
  gcongr 2 * ?_ + 2 * ?_ + ?_
  exacts [Nat.size_le_size num_le, Nat.size_le_size den_le, by omega]

theorem leafCount_div_le (y z : ℤ) : leafCount (y / z : ℚ) ≤ 2 * (leafCount y + leafCount z) := by
  have num_le : (y * z.sign).natAbs ≤ y.natAbs := by
    rw [Int.natAbs_mul, Int.natAbs_sign]
    split <;> simp
  calc leafCount (y / z : ℚ) = leafCount (mkRat (y * z.sign) z.natAbs) := by
        rw [← Rat.divInt_eq_div, Rat.divInt_eq_mkRat]
    _ ≤ 2 * (y * z.sign).natAbs.size + 2 * z.natAbs.size + 5 := leafCount_mkRat_le ..
    _ ≤ 2 * (y.natAbs.size + 2 + (z.natAbs.size + 2)) := by have := Nat.size_le_size num_le; omega
    _ ≤ 2 * (leafCount y + leafCount z) := by gcongr <;> apply size_natAbs_add_two_le

private theorem size_num_mul_den_le (p q : ℚ) : (p.num * q.den).natAbs.size ≤ p.num.natAbs.size + q.den.size := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.size_mul_le ..

theorem leafCount_rat_add_lt (p q : ℚ) : leafCount (p + q) < 2 ^ 3 * (max (leafCount p) (leafCount q) + 1) := by
  have result_le := leafCount_mkRat_le (p.num * q.den + q.num * p.den) (p.den * q.den)
  have num_le := (Nat.size_le_size (Int.natAbs_add_le (p.num * q.den) (q.num * p.den))).trans (Nat.size_add_le ..)
  have left_le := size_num_mul_den_le p q
  have right_le := size_num_mul_den_le q p
  have den_le := Nat.size_mul_le p.den q.den
  have le_left := size_add_size_le p
  have le_right := size_add_size_le q
  rw [Rat.add_def']
  omega

theorem leafCount_rat_mul_lt (p q : ℚ) : leafCount (p * q) < 2 ^ 2 * (max (leafCount p) (leafCount q) + 1) := by
  have result_le := leafCount_mkRat_le (p.num * q.num) (p.den * q.den)
  have num_le := Nat.size_mul_le p.num.natAbs q.num.natAbs
  have den_le := Nat.size_mul_le p.den q.den
  have le_left := size_add_size_le p
  have le_right := size_add_size_le q
  rw [Int.natAbs_mul] at result_le
  rw [Rat.mul_def']
  omega

theorem leafCount_rat_neg_le (q : ℚ) : leafCount (-q) ≤ leafCount q + 1 := by
  have num_le : leafCount (-q.num) ≤ leafCount q.num.natAbs + 2 := q.num.natAbs_neg ▸ leafCount_int_le (-q.num)
  have lt_num := leafCount_natAbs_lt q.num
  rw [leafCount_rat, leafCount_rat, Rat.neg_num, Rat.neg_den]
  omega

theorem leafCount_rat_inv_lt (q : ℚ) : leafCount q⁻¹ < 2 ^ 2 * (leafCount q + 1) := by
  have result_le : leafCount q⁻¹ ≤ 2 * (leafCount (q.den : ℤ) + leafCount q.num) := by
    rw [Rat.inv_def, Rat.divInt_eq_div]
    exact leafCount_div_le ..
  have den_le : leafCount (q.den : ℤ) ≤ leafCount q.den + 2 := leafCount_int_le _
  have le_num := size_natAbs_add_two_le q.num
  rw [leafCount_rat q]
  omega

theorem leafCount_round_lt (q : ℚ) : leafCount (round q) < 2 ^ 2 * (leafCount q + 1) := by
  have abs_le : |(round q : ℚ)| ≤ 2 ^ (leafCount q + 1) :=
    calc |(round q : ℚ)| = |q - (q - round q)| := by rw [sub_sub_cancel]
      _ ≤ |q| + |q - round q| := abs_sub ..
      _ ≤ 2 ^ leafCount q + 2 ^ leafCount q := add_le_add (rat_abs_lt_two_pow_leafCount q).le
        ((abs_sub_round q).trans (one_half_lt_one.le.trans (one_le_pow₀ one_le_two)))
      _ = 2 ^ (leafCount q + 1) := by ring
  have result_le : leafCount (round q) ≤ 2 * (leafCount q + 1) + 5 := leafCount_int_le_of_le (mod_cast abs_le)
  have three_le := size_add_size_le q
  omega

end QL
