/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Num.Nat.Size
import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Bits
public import QLMeta.Monomial

/-! # The values of powers of a size and of its number of digits

The number of digits is kept apart from the size: when a bound is put in for the size, its degree does not enter. -/

public section

namespace QL.Power

/-- The value at the size `x`. -/
@[expose] def val (e : Power) (x : ℕ) : ℕ := (x + 1) ^ e.lin * (x.size + 1) ^ e.log

variable {e f : Power} {x y : ℕ}

@[simp] theorem val_mk_zero (n : ℕ) : val ⟨n, 0⟩ x = (x + 1) ^ n := mul_one _
@[simp] theorem val_zero : val 0 x = 1 := val_mk_zero 0
@[simp] theorem val_one : val 1 x = x + 1 := (val_mk_zero 1).trans (pow_one _)
@[simp] theorem val_digits : digits.val x = x.size + 1 := by simp [val, digits]
@[simp] theorem val_at_zero : e.val 0 = 1 := by simp [val]
@[simp] theorem deg_zero : deg 0 = 0 := rfl
@[simp] theorem deg_add : (e + f).deg = e.deg + f.deg := Nat.add_add_add_comm ..
protected theorem add_comm : e + f = f + e := congrArg₂ mk (Nat.add_comm ..) (Nat.add_comm ..)

theorem val_pos : 0 < e.val x := Nat.mul_pos (Nat.pow_pos x.succ_pos) (Nat.pow_pos x.size.succ_pos)

theorem val_add : (e + f).val x = e.val x * f.val x := by
  change (x + 1) ^ (e.lin + f.lin) * (x.size + 1) ^ (e.log + f.log) = _
  rw [val, val, pow_add, pow_add, mul_mul_mul_comm]

theorem val_times (c : ℕ) : (e.times c).val x = e.val x ^ c := by
  rw [val, val, times, mul_pow, pow_mul, pow_mul]

protected theorem le_max_left : e ≤ max e f := ⟨Nat.le_max_left .., (Nat.le_max_left ..).trans le_add_tsub⟩
protected theorem le_max_right : f ≤ max e f := ⟨Nat.le_max_right .., (Nat.le_max_right ..).trans le_add_tsub⟩

@[gcongr] theorem val_mono (h : x ≤ y) : e.val x ≤ e.val y := by
  have := Nat.size_le_size h
  unfold val
  gcongr

theorem val_le_val (h : e ≤ f) : e.val x ≤ f.val x := by
  obtain ⟨d, lin⟩ := Nat.exists_eq_add_of_le h.1
  have log : e.log ≤ d + f.log := by have := h.2; unfold deg at this; omega
  have digits := x.size_le_self
  rw [val, val, lin, pow_add, mul_assoc]
  calc _ ≤ (x + 1) ^ e.lin * (x.size + 1) ^ (d + f.log) := by gcongr
    _ ≤ _ := by rw [pow_add]; gcongr

theorem val_le_pow : e.val x ≤ (x + 1) ^ e.deg :=
  (val_le_val (f := ⟨e.deg, 0⟩) ⟨Nat.le_add_right .., le_rfl⟩).trans_eq (val_mk_zero _)

theorem val_le_one (h : e.deg = 0) : e.val x ≤ 1 := val_le_pow.trans_eq (by rw [h, pow_zero])

theorem val_add_le : e.val (x + y) ≤ e.val x * e.val y := by
  have digits := x.size_add_le y
  have absent : x.size = 0 ∨ y.size = 0 → (x + y).size ≤ x.size + y.size := by
    rintro (zero | zero) <;> simp [Nat.size_eq_zero.1 zero]
  rw [val, val, val, mul_mul_mul_comm, ← mul_pow, ← mul_pow]
  gcongr <;> simp only [add_mul, mul_add] <;> omega

/-- At a sum of two sizes the larger one counts. -/
theorem val_add_le_max : e.val (x + y) ≤ 2 ^ e.deg * max (e.val x) (e.val y) := by
  wlog h : x ≤ y generalizing x y
  · rw [Nat.add_comm, max_comm]
    exact this (Nat.le_of_not_le h)
  have digits := (x.size_add_le y).trans_eq (congrArg (· + 1) (max_eq_right (Nat.size_le_size h)))
  rw [max_eq_right (val_mono h), val, val, deg, pow_add, mul_mul_mul_comm, ← mul_pow, ← mul_pow]
  gcongr <;> omega

/-- One factor `x + 1` is taken out; the rest does not depend on `x ≤ y`. -/
theorem exists_val_le (e : Power) : ∃ d : Power, max e 1 = 1 + d ∧ ∀ {x y}, x ≤ y → e.val x ≤ (x + 1) * d.val y := by
  obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le (Power.le_max_right (e := e) (f := 1)).1
  have split : max e 1 = 1 + (⟨a, (max e 1).log⟩ : Power) := congrArg₂ mk ha (Nat.zero_add _).symm
  refine ⟨_, split, fun h => (val_le_val (split ▸ Power.le_max_left (f := 1))).trans ?_⟩
  rw [val_add, val_one]
  exact Nat.mul_le_mul_left _ (val_mono h)

end QL.Power
