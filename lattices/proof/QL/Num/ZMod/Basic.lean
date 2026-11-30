/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import QL.Tactic.Small

/-! # The ring `ℤ_n`: representatives, subgroups, ideals -/

public section

namespace ZMod

variable {M : Type*} [AddCommMonoid M] {n : ℕ}

theorem two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem sum_univ_two (f : ZMod 2 → M) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

theorem natAbs_cast (x : ZMod n) : (x.cast : ℤ).natAbs = x.val := by cases n <;> rfl

theorem valMinAbs_eq (x : ZMod n) :
    x.valMinAbs = if n = 0 ∨ x.val ≤ n / 2 then (x.cast : ℤ) else x.cast - n := by
  cases n
  · rfl
  · simp [valMinAbs_def_pos]

theorem valMinAbs_intCast {b w : ℕ} {z : ℤ} (h : 2 * |z| < 2 ^ b) (hb : b ≤ w) : (z : ZMod (2 ^ w)).valMinAbs = z :=
  have := abs_lt.1 (show |2 * z| < 2 ^ w by rw [abs_mul, abs_two]; exact h.trans_le (pow_le_pow_right₀ one_le_two hb))
  (valMinAbs_spec ..).2 ⟨rfl, by push_cast; constructor <;> linarith⟩

theorem inv_eq_cast (x : ZMod n) :
    x⁻¹ = ((if n = 0 then (x.cast : ℤ).sign else x.val.gcdA n : ℤ) : ZMod n) := by
  cases n <;> rfl

theorem coprime_iff_isUnit (x : ZMod n) : x.val.Coprime n ↔ IsUnit x := by
  cases n
  · exact (Nat.coprime_zero_right _).trans Int.isUnit_iff_natAbs_eq.symm
  · rw [← isUnit_iff_coprime, natCast_zmod_val]

variable [NeZero n]

theorem finEquiv_apply (j : Fin n) : finEquiv n j = (j.1 : ZMod n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact (Fin.cast_val_eq_self j).symm

theorem sum_val (f : ℕ → M) : ∑ x : ZMod n, f x.val = ∑ c ∈ .range n, f c := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact Fin.sum_univ_eq_sum_range f _

/-- A subgroup of index `d` consists of multiples of `d`. -/
theorem index_dvd_of_mem {H : AddSubgroup (ZMod n)} {z : ℤ} (hz : (z : ZMod n) ∈ H) : (H.index : ℤ) ∣ z := by
  have killed : ((Nat.card H * z : ℤ) : ZMod n) = 0 := by
    rw [Int.cast_mul, Int.cast_natCast, ← nsmul_eq_mul]
    exact congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨_, hz⟩ : H)))
  have n_eq : (n : ℤ) = Nat.card H * H.index := mod_cast (H.card_mul_index.trans (Nat.card_zmod n)).symm
  rwa [intCast_zmod_eq_zero_iff_dvd, n_eq, mul_dvd_mul_iff_left (mod_cast Nat.card_pos.ne')] at killed

end ZMod
