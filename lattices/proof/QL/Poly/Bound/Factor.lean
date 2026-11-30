/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Bits

/-! # Constant factors

A factor is a number with few leading digits. Sums, products and powers are rounded up to this form, so that a sum of
`n` terms costs `log n` digits and not `n`. -/

public section

namespace QL

/-- The number `(lead + 1) * 2 ^ exp`. -/
structure Factor where
  lead : ℕ
  exp : ℕ
deriving @[expose] DecidableEq

namespace Factor

variable (a b : Factor)

/-- The number that the factor stands for. -/
@[expose] def val : ℕ := (a.lead + 1) * 2 ^ a.exp

/-- A factor with 16 leading digits that is at least `n * 2 ^ e`. -/
@[expose] def above (n e : ℕ) : Factor := ⟨(n - 1) >>> (n.log2 - 15), e + (n.log2 - 15)⟩

/-- The factor in units of `2 ^ e`, rounded up. -/
@[expose] def units (e : ℕ) : ℕ := if e ≤ a.exp then (a.lead + 1) <<< (a.exp - e) else a.lead >>> (e - a.exp) + 1

/-- Two factors are combined by `f` in a common unit. -/
@[expose, inline] def combine (f : ℕ → ℕ → ℕ) : Factor :=
  let e := max a.exp b.exp - 32
  above (f (a.units e) (b.units e)) e

instance : One Factor := ⟨⟨0, 0⟩⟩
instance : Max Factor := ⟨(combine · · max)⟩
instance : Add Factor := ⟨(combine · · (· + ·))⟩
instance : Mul Factor := ⟨fun a b => above ((a.lead + 1) * (b.lead + 1)) (a.exp + b.exp)⟩
instance : Pow Factor ℕ := ⟨fun a c => c.binaryRec 1 fun odd _ x => bif odd then x * x * a else x * x⟩

/-- An exponent of two that bounds the factor. -/
@[expose] def bits : ℕ := a.lead.size + a.exp

variable {a b} {c e n : ℕ}

@[simp] theorem val_one : val 1 = 1 := rfl

@[simp] theorem val_mk_zero : val ⟨0, e⟩ = 2 ^ e := one_mul _

theorem val_pos : 0 < a.val := Nat.mul_pos a.lead.succ_pos a.exp.two_pow_pos

private theorem lt_succ_shift (n s : ℕ) : n < (n >>> s + 1) * 2 ^ s := by
  rw [Nat.shiftRight_eq_div_pow, mul_comm]
  exact Nat.lt_mul_div_succ n s.two_pow_pos

theorem le_above : n * 2 ^ e ≤ (above n e).val := by
  rw [above, val, pow_add, mul_comm (2 ^ e), ← mul_assoc]
  exact Nat.mul_le_mul_right _ ((le_tsub_add (a := 1)).trans (lt_succ_shift (n - 1) _))

private theorem le_units : a.val ≤ a.units e * 2 ^ e := by
  unfold units val
  split
  · rw [Nat.shiftLeft_eq, mul_assoc, ← pow_add, Nat.sub_add_cancel ‹_›]
  · calc _ ≤ (a.lead >>> (e - a.exp) + 1) * 2 ^ (e - a.exp) * 2 ^ a.exp := Nat.mul_le_mul_right _ (lt_succ_shift ..)
      _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]

protected theorem le_max : a.val ≤ (max a b).val ∧ b.val ≤ (max a b).val :=
  ⟨le_units.trans ((Nat.mul_le_mul_right _ (le_max_left ..)).trans le_above),
    le_units.trans ((Nat.mul_le_mul_right _ (le_max_right ..)).trans le_above)⟩

theorem le_add : a.val + b.val ≤ (a + b).val :=
  (Nat.add_le_add le_units le_units).trans ((Nat.add_mul ..).ge.trans le_above)

theorem le_mul : a.val * b.val ≤ (a * b).val := le_trans (by rw [val, val, mul_mul_mul_comm, ← pow_add]) le_above

theorem le_pow : a.val ^ c ≤ (a ^ c).val := by
  induction c using Nat.binaryRec with
  | zero => exact le_rfl
  | bit odd c ih =>
    have square := (Nat.mul_le_mul ih ih).trans le_mul
    have step : a ^ Nat.bit odd c = bif odd then a ^ c * a ^ c * a else a ^ c * a ^ c := Nat.binaryRec_eq _ _ (.inl rfl)
    rw [step, Nat.bit_val, pow_add, two_mul, pow_add]
    cases odd
    exacts [(mul_one _).trans_le square, (Nat.mul_le_mul square (pow_one _).le).trans le_mul]

theorem le_bits : a.val ≤ 2 ^ a.bits := (Nat.mul_le_mul_right _ a.lead.lt_size_self).trans_eq (pow_add ..).symm

end Factor

end QL
