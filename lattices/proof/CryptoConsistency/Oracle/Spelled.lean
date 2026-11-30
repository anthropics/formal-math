/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import ConsistencyDefs.Problems
import CryptoConsistency.Strings.Input
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Size

/-! # The string that a query spells

A query is a string, then a 1, then zeros. The query 0, which has no 1, spells the empty string, as the query 1 does. -/

namespace Crypto.Complexity.Oracles

/-! ## From the string to a query -/

/-- Binary digits that end with a 1 are those of their number. -/
theorem bits_append_true (x : List Bool) : (BitVec.ofBoolListLE (x ++ [true])).toNat.bits = x ++ [true] := by
  induction x with
  | nil => simp [BitVec.ofBoolListLE]
  | cons b x ih =>
    rw [List.cons_append, BitVec.ofBoolListLE, BitVec.toNat_concat, Nat.mul_comm, ← Nat.bit_val,
      Nat.bits_append_bit _ _ fun h => by simp [h] at ih, ih]

/-- The string, then a 1, then zeros. -/
@[expose] public def marked (w : ℕ) (x : List Bool) : BitVec w := (BitVec.ofBoolListLE (x ++ [true])).setWidth w

/-- The marked string spells the string, if the width has room for the 1. -/
public theorem spelled_marked {w : ℕ} {x : List Bool} (h : x.length < w) : spelled (marked w x) = x := by
  rw [spelled, marked, BitVec.toNat_setWidth_of_le (by simpa), bits_append_true, List.dropLast_concat]

/-! ## From a query to the string -/

/-- The length of the string is the position of the highest 1. -/
public theorem length_spelled {w : ℕ} (q : BitVec w) : (spelled q).length = q.toNat.log2 := by
  rw [spelled, List.length_dropLast, Nat.size_eq_bits_len, log2_eq_size_sub_one]

/-- The string is the query without its highest 1. -/
public theorem getD_spelled {w : ℕ} (q : BitVec w) (i : ℕ) :
    (spelled q).getD i false = (q.getLsbD i && i ≠ (spelled q).length) := by
  rw [← BitVec.testBit_toNat]
  obtain lt | rfl | gt := lt_trichotomy i (spelled q).length
  · simp only [spelled, List.length_dropLast] at lt
    simp [spelled, Nat.testBit_eq_inth, List.getI_eq_getElem _ (show i < q.toNat.bits.length by omega), lt, lt.ne]
  · simp
  · simp [gt.le, Nat.testBit_lt_two_pow
      (Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right two_pos (length_spelled q ▸ gt)))]

/-- The string is no longer than the query. -/
public theorem length_spelled_le {n : ℕ} (q : BitVec n) : (spelled q).length ≤ n := by
  rw [length_spelled]
  by_cases h : q.toNat = 0
  exacts [by simp [h], ((Nat.log2_lt h).2 q.isLt).le]

/-- A query, followed by zeros, as a longer string. -/
public theorem exists_padded {w m : ℕ} (q : BitVec w) (h : w ≤ m) : ∃ z : List Bool, z.length = m ∧
    (BitVec.ofBoolListLE z).toNat = q.toNat :=
  forall_bitVec (Φ := fun m y => ∃ z : List Bool, z.length = m ∧ (BitVec.ofBoolListLE z).toNat = y.toNat)
    (fun z => ⟨z, rfl, rfl⟩) m (q.setWidth m) |>.imp fun _ => .imp_right (·.trans (BitVec.toNat_setWidth_of_le h))

/-- The strings that, read as queries, spell a member of `L`. -/
@[expose] public def spellings (L : Language Bool) : Language Bool := {y | spelled (BitVec.ofBoolListLE y) ∈ L}

end Crypto.Complexity.Oracles
