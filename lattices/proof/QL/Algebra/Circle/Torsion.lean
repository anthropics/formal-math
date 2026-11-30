/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Data.ZMod.ValMinAbs
public import QL.Tactic.Small

/-! # The points of finite order of `ℝ/ℤ` -/

public section

theorem ZMod.norm_toAddCircle {o : ℕ} [NeZero o] (k : ZMod o) :
    ‖ZMod.toAddCircle k‖ = |(k.valMinAbs : ℝ)| / o := by
  have ho : (0 : ℝ) < o := by exact_mod_cast NeZero.pos o
  conv_lhs => rw [← k.coe_valMinAbs, ZMod.toAddCircle_intCast]
  rw [← abs_of_pos ho, ← abs_div, abs_of_pos ho, AddCircle.norm_coe_eq_abs_iff _ one_ne_zero, abs_div, abs_of_pos ho,
    abs_one, div_le_div_iff₀ ho two_pos, one_mul]
  have := k.natAbs_valMinAbs_le
  have : |k.valMinAbs| * 2 ≤ o := by rw [Int.abs_eq_natAbs]; omega
  exact_mod_cast this

namespace QL

theorem coe_unitAddCircle_eq_zero {x : ℝ} : (x : UnitAddCircle) = 0 ↔ ∃ z : ℤ, x = z := by
  rw [AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

/-- A number is `c / q` modulo `1` if and only if `q` times it is an integer in the class `c`. -/
theorem coe_eq_toAddCircle {q : ℕ} [NeZero q] {x : ℝ} {c : ZMod q} :
    (x : UnitAddCircle) = ZMod.toAddCircle c ↔ ∃ z : ℤ, (z : ZMod q) = c ∧ q * x = z := by
  have hq : (q : ℝ) ≠ 0 := NeZero.ne _
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective c
  rw [ZMod.toAddCircle_intCast, ← sub_eq_zero, ← AddCircle.coe_sub, coe_unitAddCircle_eq_zero]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨y + q * k, by simp, by push_cast; rw [← hk]; field⟩
  · rintro ⟨z, same, hz⟩
    obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 same.symm
    refine ⟨k, mul_left_cancel₀ hq ?_⟩
    rw [mul_sub, hz, mul_div_cancel₀ _ hq]
    exact_mod_cast hk

theorem mem_range_toAddCircle {o : ℕ} [NeZero o] {t : UnitAddCircle} (h : o • t = 0) :
    t ∈ (ZMod.toAddCircle (N := o)).range := by
  induction t using QuotientAddGroup.induction_on with | H y =>
  obtain ⟨z, hz⟩ := coe_unitAddCircle_eq_zero.1 (by simpa using h : ((o * y : ℝ) : UnitAddCircle) = 0)
  exact ⟨z, (coe_eq_toAddCircle.2 ⟨z, rfl, hz⟩).symm⟩

theorem card_range_toAddCircle (o : ℕ) [NeZero o] : Nat.card (ZMod.toAddCircle (N := o)).range = o := by
  rw [← Nat.card_congr (AddMonoidHom.ofInjective (ZMod.toAddCircle_injective o)).toEquiv, Nat.card_zmod]

/-- A subgroup of `ℝ/ℤ` with `o` elements is `o⁻¹ℤ/ℤ`. -/
theorem eq_range_toAddCircle {H : AddSubgroup UnitAddCircle} {o : ℕ} [NeZero o] (card : Nat.card H = o) :
    H = (ZMod.toAddCircle (N := o)).range :=
  AddSubgroup.eq_of_le_of_card_ge
    (fun t ht => mem_range_toAddCircle (card ▸ congrArg Subtype.val (card_nsmul_eq_zero' (x := (⟨t, ht⟩ : H)))))
    (by rw [card, card_range_toAddCircle])

end QL
