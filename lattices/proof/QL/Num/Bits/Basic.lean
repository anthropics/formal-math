/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.Basic
public import PaperDetails.Common.Strings
public import QL.Comb.List.Horner
import Crypto.Util.NatBits
import QL.Comb.List.Basic

/-! # Binary digits: `natOfBits` and `lowBits` are inverse to each other; a number is the sum of its digits -/

public section

namespace QL

open List

variable {u v : List Bool}

theorem natOfBits_lt (l : List Bool) : natOfBits l < 2 ^ l.length := by
  induction l with
  | nil => simp [natOfBits]
  | cons b l ih => rw [List.length_cons, Nat.pow_succ]; cases b <;> simp [natOfBits, Nat.bit] at * <;> omega

theorem lowBits_succ (k x : ℕ) : lowBits (k + 1) x = x.testBit 0 :: lowBits k (x / 2) := by
  simp [lowBits, List.range_succ_eq_map, Function.comp_def, Nat.testBit_succ]

theorem natOfBits_lowBits (k x : ℕ) : natOfBits (lowBits k x) = x % 2 ^ k := by
  induction k generalizing x with
  | zero => exact (Nat.mod_one x).symm
  | succ k ih =>
    rw [lowBits_succ, Nat.pow_succ', Nat.mod_mul, ← ih, Nat.add_comm]
    exact (Nat.bit_val ..).trans (by rw [Nat.toNat_testBit, Nat.pow_zero, Nat.div_one, natOfBits])

theorem testBit_natOfBits (l : List Bool) (i : ℕ) : (natOfBits l).testBit i = l.getD i false :=
  l.testBit_foldr_bit i

@[simp] theorem natOfBits_bits (n : ℕ) : natOfBits n.bits = n :=
  foldr_bit_bits n

theorem natOfBits_eq_horner (l : List Bool) : natOfBits l = horner 2 (l.map Bool.toNat) := by
  induction l with
  | nil => rfl
  | cons b l ih => exact (Nat.bit_val ..).trans (by rw [map_cons, horner_cons, ← ih, add_comm, natOfBits])

@[simp] theorem length_lowBits (k x : ℕ) : (lowBits k x).length = k := by simp [lowBits]

theorem lowBits_mod (k x : ℕ) : lowBits k (x % 2 ^ k) = lowBits k x :=
  map_congr_left fun i hi => by simp [mem_range.1 hi]

theorem lowBits_natOfBits (k : ℕ) (l : List Bool) : lowBits k (natOfBits l) = l.takeD k false := by
  simp only [lowBits, funext (testBit_natOfBits l), map_getD_range]

/-- Strings of one length are determined by the numbers that they spell. -/
theorem eq_of_natOfBits_eq (len : u.length = v.length) (h : natOfBits u = natOfBits v) : u = v := by
  rw [← takeD_of_length_eq (d := false) len, ← lowBits_natOfBits, h, lowBits_natOfBits, takeD_of_length_eq rfl]

theorem natOfBits_ofFn {n : ℕ} (f : Fin n → Bool) : natOfBits (ofFn f) = Nat.ofBits f :=
  Nat.eq_of_testBit_eq fun i => by rw [testBit_natOfBits, Nat.testBit_ofBits]; split <;> simp [*]

end QL

namespace Nat

open Finset QL

variable {x y k : ℕ}

/-- Numbers below `2^k` with the same `k` lowest digits are equal. -/
theorem eq_of_testBit_eq_of_lt (hx : x < 2 ^ k) (hy : y < 2 ^ k) (h : ∀ i < k, x.testBit i = y.testBit i) : x = y := by
  rw [← mod_eq_of_lt hx, ← mod_eq_of_lt hy]
  exact eq_of_testBit_eq fun i => by by_cases lt : i < k <;> simp [h, lt]

theorem ofBits_eq_sum (f : Fin k → Bool) : ofBits f = ∑ i, (f i).toNat * 2 ^ (i : ℕ) := by
  simp [← natOfBits_ofFn, natOfBits_eq_horner, List.map_ofFn, List.horner_ofFn, mul_comm]

end Nat

theorem ZMod.ext_of_testBit {q k : ℕ} [NeZero q] (hq : q ≤ 2 ^ k) {x y : ZMod q}
    (h : ∀ i < k, x.val.testBit i = y.val.testBit i) : x = y :=
  ZMod.val_injective q (Nat.eq_of_testBit_eq_of_lt (x.val_lt.trans_le hq) (y.val_lt.trans_le hq) h)
