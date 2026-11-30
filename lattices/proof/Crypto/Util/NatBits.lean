/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size

/-! # Binary digits: their number; the number `l.foldr Nat.bit 0` with the digits `l`, the lowest first -/

public theorem Crypto.log2_eq_size_sub_one (v : ℕ) : v.log2 = v.size - 1 := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp [Nat.log2]
  · have h1 : v.size ≤ v.log2 + 1 := Nat.size_le.2 Nat.lt_log2_self
    have h2 : v.log2 < v.size := Nat.lt_size.2 (Nat.log2_self_le (Nat.ne_of_gt hv))
    omega

namespace List

public theorem testBit_foldr_bit (l : List Bool) (i : ℕ) : (l.foldr Nat.bit 0).testBit i = l.getD i false := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih => cases i <;> simp [Nat.testBit_bit_succ, ih]

public theorem foldr_bit_map_testBit (n x : ℕ) : ((range n).map x.testBit).foldr Nat.bit 0 = x % 2 ^ n := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < n <;> simp [testBit_foldr_bit, hi]

public theorem foldr_bit_bits (n : ℕ) : n.bits.foldr Nat.bit 0 = n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n h ih => rw [Nat.bits_append_bit n b h, foldr_cons, ih]

end List
