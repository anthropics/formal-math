/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Size.Nat
import QL.Num.Int
import QL.Num.Nat.Size

/-! # The sizes of integers and residue classes -/

public section

namespace QL

theorem leafCount_natAbs_lt (z : ℤ) : leafCount z.natAbs < leafCount z := Nat.lt_add_of_pos_left (BinaryTree.size_pos _)

theorem leafCount_int_le (z : ℤ) : leafCount z ≤ leafCount z.natAbs + 2 := by
  change (enc (decide (z < 0))).size + leafCount z.natAbs ≤ _
  cases decide (z < 0) <;> simp <;> omega

theorem size_natAbs_add_two_le (z : ℤ) : z.natAbs.size + 2 ≤ leafCount z :=
  Nat.lt_of_le_of_lt (size_lt_leafCount _) (leafCount_natAbs_lt z)

theorem size_natAbs_lt_leafCount (z : ℤ) : z.natAbs.size < leafCount z :=
  (size_lt_leafCount _).trans (leafCount_natAbs_lt z)

theorem leafCount_int_le_size (z : ℤ) : leafCount z ≤ 2 * z.natAbs.size + 3 :=
  (leafCount_int_le z).trans (Nat.add_le_add_right (leafCount_nat_le _) 2)

theorem natAbs_lt_two_pow_leafCount (z : ℤ) : z.natAbs < 2 ^ leafCount z :=
  Nat.size_le.1 (size_natAbs_lt_leafCount z).le

theorem abs_lt_two_pow_leafCount (z : ℤ) : |z| < 2 ^ leafCount z := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast natAbs_lt_two_pow_leafCount z

theorem natAbs_le_of_leafCount {x : ℤ} {b : ℕ} (h : leafCount x ≤ b) : x.natAbs ≤ 2 ^ b :=
  (natAbs_lt_two_pow_leafCount x).le.trans (Nat.pow_le_pow_right two_pos h)

theorem abs_le_of_leafCount {x : ℤ} {b : ℕ} (h : leafCount x ≤ b) : |x| ≤ 2 ^ b :=
  (abs_lt_two_pow_leafCount x).le.trans (pow_le_pow_right₀ one_le_two h)

theorem leafCount_int_le_of_le {z : ℤ} {k : ℕ} (h : |z| ≤ 2 ^ k) : leafCount z ≤ 2 * k + 5 := by
  rw [Int.abs_eq_natAbs] at h
  exact (leafCount_int_le z).trans (Nat.add_le_add_right (leafCount_nat_le_of_le (mod_cast h)) 2)

theorem leafCount_int_mono {y z : ℤ} (h : |y| ≤ |z|) : leafCount y ≤ 2 * leafCount z := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.ofNat_le] at h
  calc leafCount y ≤ 2 * y.natAbs.size + 3 := leafCount_int_le_size y
    _ ≤ 2 * (z.natAbs.size + 2) := by have := Nat.size_le_size h; omega
    _ ≤ 2 * leafCount z := Nat.mul_le_mul_left 2 (size_natAbs_add_two_le z)

/-! ## The results of operations -/

section
variable {x y z : ℤ}

private theorem le_of_size_le (h : z.natAbs.size ≤ x.natAbs.size + y.natAbs.size) :
    leafCount z ≤ 2 * (leafCount x + leafCount y) := by
  have := leafCount_int_le_size z
  have := size_natAbs_add_two_le x
  have := size_natAbs_add_two_le y
  omega

theorem leafCount_int_mul_le : leafCount (x * y) ≤ 2 * (leafCount x + leafCount y) :=
  le_of_size_le (Int.natAbs_mul .. ▸ Nat.size_mul_le ..)

end

/-! ## Residue classes -/

theorem leafCount_zmod_le {q : ℕ} [NeZero q] (x : ZMod q) : leafCount x ≤ 3 * leafCount q + 2 :=
  calc leafCount x = leafCount q + leafCount (x.val : ℤ) := by rw [← ZMod.cast_eq_val]; rfl
    _ ≤ leafCount q + (leafCount x.val + 2) := Nat.add_le_add_left (leafCount_int_le _) _
    _ ≤ leafCount q + (2 * leafCount q + 2) := by gcongr; exact leafCount_nat_mono x.val_lt.le
    _ = 3 * leafCount q + 2 := by ring

theorem leafCount_lt_leafCount_zmod {q : ℕ} (x : ZMod q) : leafCount q < leafCount x :=
  Nat.lt_add_of_pos_right (BinaryTree.size_pos _)

theorem leafCount_zmod_le_mul {q : ℕ} [NeZero q] (x y : ZMod q) : leafCount x ≤ 3 * leafCount y :=
  calc leafCount x ≤ 3 * (leafCount q + 1) := (leafCount_zmod_le x).trans (by omega)
    _ ≤ 3 * leafCount y := Nat.mul_le_mul_left 3 (leafCount_lt_leafCount_zmod y)

end QL
