/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.Basic
public import QL.Tactic.Small
import Mathlib.Data.ZMod.Units

/-! # The numbers `p^f = m k + 1`, `f` the order of `p` modulo `m` -/

public section

namespace QL

variable {m p : ℕ}

/-- The number `k` with `p^f = m k + 1`, `f` the order of `p` modulo `m`. -/
noncomputable def orderQuot (m p : ℕ) : ℕ := (p ^ orderOf (p : ZMod m) - 1) / m

theorem _root_.ZMod.orderOf_natCast_pos (h : p.Coprime m) : 0 < orderOf (p : ZMod m) :=
  (isOfFinOrder_iff_isUnit.2 ((ZMod.isUnit_iff_coprime ..).2 h)).orderOf_pos

theorem pow_orderOf_eq (hp : 0 < p) : p ^ orderOf (p : ZMod m) = m * orderQuot m p + 1 := by
  have one_le := Nat.one_le_pow (orderOf (p : ZMod m)) p hp
  have dvd : m ∣ p ^ orderOf (p : ZMod m) - 1 := (Nat.modEq_iff_dvd' one_le).1
    ((ZMod.natCast_eq_natCast_iff ..).1 (by push_cast; exact (pow_orderOf_eq_one _).symm))
  rw [orderQuot, Nat.mul_div_cancel' dvd, Nat.sub_add_cancel one_le]

theorem orderQuot_pos (hp : 1 < p) (h : p.Coprime m) : 0 < orderQuot m p := by
  have one_lt := Nat.one_lt_pow (ZMod.orderOf_natCast_pos h).ne' hp
  rw [pow_orderOf_eq hp.pos] at one_lt
  exact Nat.pos_of_mul_pos_left (Nat.lt_of_succ_lt_succ one_lt)

theorem injOn_orderQuot : Set.InjOn (orderQuot m) {p | p.Prime ∧ p.Coprime m} := fun p hp q hq same => by
  have dvd := dvd_pow_self p (ZMod.orderOf_natCast_pos hp.2).ne'
  rw [pow_orderOf_eq hp.1.pos, same, ← pow_orderOf_eq hq.1.pos] at dvd
  exact (Nat.prime_dvd_prime_iff_eq hp.1 hq.1).1 (hp.1.dvd_of_dvd_pow dvd)

end QL
