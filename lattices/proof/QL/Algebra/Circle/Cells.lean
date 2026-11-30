/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Digits
public import QLStatement.Base.Routines.Rounding
public import QL.Algebra.Circle.Torsion
public import QL.Tactic.Num.Sign
import QL.Num.Round.Floor

/-! # The circle `ℝ/ℤ`: representatives, cells and their edges -/

public section

namespace QL.Common

open Set

variable {p p' N : ℕ} {η : ℝ}

@[simp] theorem coe_rep (b : UnitAddCircle) : (b.rep : UnitAddCircle) = b := AddCircle.coe_equivIco

@[sign] theorem rep_nonneg (b : UnitAddCircle) : 0 ≤ b.rep := (AddCircle.equivIco 1 0 b).2.1

theorem rep_lt_one (b : UnitAddCircle) : b.rep < 1 := (AddCircle.equivIco 1 0 b).2.2.trans_eq (zero_add 1)

theorem rep_coe (x : ℝ) : UnitAddCircle.rep x = Int.fract x := by
  rw [UnitAddCircle.rep, AddCircle.coe_equivIco_mk_apply, div_one, mul_one]

private theorem trunc_eq_floor (p : ℕ) (b : UnitAddCircle) : trunc p b = (⌊(2 : ℝ) ^ p * b.rep⌋ : ℤ) := by
  simp [trunc, cell]

theorem cell_coe (N : ℕ) (c x : ℝ) : cell N c (x : UnitAddCircle) = (⌊N * x + c⌋ : ℤ) := by
  rw [cell, rep_coe, Int.fract,
    show N * (x - ⌊x⌋) + c = N * x + c - (N * ⌊x⌋ : ℤ) by push_cast; ring, Int.floor_sub_intCast]
  simp

theorem trunc_coe (p : ℕ) (x : ℝ) : trunc p (x : UnitAddCircle) = (⌊(2 : ℝ) ^ p * x⌋ : ℤ) := by
  simp [trunc, cell_coe]

theorem val_trunc (p : ℕ) (b : UnitAddCircle) : ((trunc p b).val : ℤ) = ⌊(2 : ℝ) ^ p * b.rep⌋ := by
  rw [trunc_eq_floor, ZMod.val_intCast]
  exact Int.emod_eq_of_lt (by positivity)
    (Int.floor_lt.2 (by push_cast; exact mul_lt_of_lt_one_right (by positivity) (rep_lt_one b)))

theorem cell_add_toAddCircle [NeZero N] (c : ℝ) (b : UnitAddCircle) (z : ZMod N) :
    cell N c (b + ZMod.toAddCircle z) = cell N c b + z := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [ZMod.toAddCircle_apply, ← AddCircle.coe_add, cell_coe, cell_coe, mul_add, mul_div_cancel₀ _ (NeZero.ne _),
    add_right_comm, Int.floor_add_natCast]
  simp

theorem dropTo_trunc (h : p' ≤ p) (b : UnitAddCircle) : dropTo p' (trunc p b) = trunc p' b := by
  rw [dropTo, ← Int.cast_natCast, Int.natCast_div, val_trunc, trunc_eq_floor, ← Int.floor_div_natCast]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  congr 2
  rw [Nat.add_sub_cancel_left, pow_add]
  push_cast
  field_simp

/-- Truncation moves a point by less than `2^(-p)`. -/
theorem norm_sub_trunc_le (p : ℕ) (b : UnitAddCircle) : ‖b - ZMod.toAddCircle (trunc p b)‖ ≤ 1 / 2 ^ p := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
  rw [trunc_coe, ZMod.toAddCircle_intCast, ← AddCircle.coe_sub]
  refine QuotientAddGroup.norm_mk_le_norm.trans ?_
  rw [Real.norm_eq_abs, Nat.cast_pow, Nat.cast_ofNat, show x - ⌊2 ^ p * x⌋ / 2 ^ p = Int.fract (2 ^ p * x) / 2 ^ p by
    rw [Int.fract]; field_simp, abs_of_nonneg (div_nonneg (Int.fract_nonneg _) (by positivity))]
  gcongr
  exact (Int.fract_lt_one _).le

/-! ## The edges of the cells -/

/-- The points within `η` of one of the `N` discontinuities of `cell N a`. -/
@[expose] def cellEdge (N : ℕ) (a η : ℝ) : Set UnitAddCircle := {b | ‖N • b + a‖ ≤ N * η}

theorem norm_coe_sub_le {x y : ℝ} : ‖(x : UnitAddCircle) - y‖ ≤ |x - y| :=
  AddCircle.coe_sub 1 x y ▸ QuotientAddGroup.norm_mk_le_norm

private theorem coe_mem_cellEdge_iff {a x : ℝ} : ↑x ∈ cellEdge N a η ↔ ∃ z : ℤ, |N * x + a - z| ≤ N * η := by
  rw [cellEdge, mem_ofPred, ← AddCircle.coe_nsmul, ← AddCircle.coe_add, UnitAddCircle.norm_eq, nsmul_eq_mul]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨z, h⟩ => (round_le _ z).trans h⟩

/-- A number lies in the edge if and only if it is within `η` of a point of `N⁻¹(ℤ - a)`. -/
theorem coe_mem_cellEdge [NeZero N] {a x : ℝ} : ↑x ∈ cellEdge N a η ↔ ∃ z : ℤ, |x - (z - a) / N| ≤ η := by
  have pos : (0 : ℝ) < N := by positivity
  refine coe_mem_cellEdge_iff.trans (exists_congr fun z => ?_)
  rw [sub_div' pos.ne', abs_div, abs_of_pos pos, div_le_iff₀' pos, mul_comm x, sub_sub_eq_add_sub]

/-- Away from the edges an approximation has the same integer part. -/
theorem floor_eq_of_notMem_cellEdge {a x y : ℝ} (far : ↑x ∉ cellEdge N a η) (near : |y - x| ≤ η) :
    ⌊N * y + a⌋ = ⌊N * x + a⌋ := by
  by_contra ne
  have close : |N * y + a - (N * x + a)| ≤ N * η := by
    grw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, Nat.abs_cast, near]
  exact far (coe_mem_cellEdge_iff.2 (exists_int_of_floor_ne close ne))

theorem round_eq_of_notMem_cellEdge {x y : ℝ} (far : ↑x ∉ cellEdge N (1 / 2) η) (near : |y - x| ≤ η) :
    round (N * y) = round (N * x) := by
  rw [round_eq, round_eq, floor_eq_of_notMem_cellEdge far near]

theorem cell_eq_of_notMem_cellEdge {a : ℝ} {b b' : UnitAddCircle} (far : b ∉ cellEdge N a η) (near : ‖b - b'‖ ≤ η) :
    cell N a b' = cell N a b := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective b
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective ((x : UnitAddCircle) - b')
  rw [← hy, UnitAddCircle.norm_eq] at near
  obtain rfl : b' = (x - (y - round y) : ℝ) := by
    simp [hy, (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨round y, zsmul_one _⟩]
  rw [cell_coe, cell_coe, floor_eq_of_notMem_cellEdge far (by rwa [sub_sub_cancel_left, abs_neg])]

theorem trunc_eq_of_notMem_cellEdge {p : ℕ} {b b' : UnitAddCircle} (far : b ∉ cellEdge (2 ^ p) 0 η)
    (near : ‖b - b'‖ ≤ η) : trunc p b' = trunc p b :=
  cell_eq_of_notMem_cellEdge far near

end QL.Common
