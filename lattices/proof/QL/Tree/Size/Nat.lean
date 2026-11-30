/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Tree.Size.List
public import QL.Tree.Injective
public import Mathlib.Data.Nat.Size
import QL.Num.Nat.Size

/-! # The sizes of natural numbers -/

public section

namespace QL

variable {k m n : ℕ}

theorem size_lt_leafCount (n : ℕ) : n.size < leafCount n := n.size_eq_bits_len ▸ length_lt_leafCount n.bits

theorem leafCount_nat_le (n : ℕ) : leafCount n ≤ 2 * n.size + 1 := n.size_eq_bits_len ▸ leafCount_bits_le n.bits

theorem leafCount_le_of_size_le (h : n.size ≤ k) : leafCount n ≤ 2 * k + 1 := (leafCount_nat_le n).trans (by gcongr)

theorem leafCount_le_of_le {n D : ℕ} (h : n ≤ D) : leafCount n ≤ 2 * D + 1 :=
  leafCount_le_of_size_le (n.size_le_self.trans h)

theorem lt_two_pow_leafCount (n : ℕ) : n < 2 ^ leafCount n := Nat.size_le.1 (size_lt_leafCount n).le

theorem le_of_leafCount {x b : ℕ} (h : leafCount x ≤ b) : x ≤ 2 ^ b :=
  (lt_two_pow_leafCount x).le.trans (Nat.pow_le_pow_right two_pos h)

theorem leafCount_nat_le_of_lt {n k : ℕ} (h : n < 2 ^ k) : leafCount n ≤ 2 * k + 1 :=
  leafCount_le_of_size_le (Nat.size_le.2 h)

theorem leafCount_nat_le_of_le {n k : ℕ} (h : n ≤ 2 ^ k) : leafCount n ≤ 2 * k + 3 :=
  leafCount_nat_le_of_lt (k := k + 1) (h.trans_lt (Nat.pow_lt_pow_succ one_lt_two))

theorem leafCount_two_pow_le : leafCount (2 ^ k) ≤ 2 * k + 3 := leafCount_nat_le_of_le le_rfl

theorem leafCount_nat_mono {m n : ℕ} (h : m ≤ n) : leafCount m ≤ 2 * leafCount n :=
  calc leafCount m ≤ 2 * m.size + 1 := leafCount_nat_le m
    _ ≤ 2 * (n.size + 1) := by have := Nat.size_le_size h; omega
    _ ≤ 2 * leafCount n := Nat.mul_le_mul_left 2 (size_lt_leafCount n)

theorem leafCount_fin_le (j : Fin n) : leafCount j ≤ 2 * leafCount n := leafCount_nat_mono j.2.le

/-! ## One more binary digit -/

private theorem leafCount_bit {b : Bool} {m : ℕ} (h : m = 0 → b = true) :
    leafCount (Nat.bit b m) = leafCount b + leafCount m := by
  change leafCount (Nat.bit b m).bits = _
  rw [Nat.bits_append_bit _ _ h]
  rfl

theorem leafCount_bit_le (b : Bool) (m : ℕ) : leafCount (Nat.bit b m) ≤ leafCount m + 2 := by
  by_cases h : m = 0 → b = true
  · rw [leafCount_bit h]
    cases b <;> simp [leafCount] <;> omega
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ b = false := by simpa using h
    simp

end QL
