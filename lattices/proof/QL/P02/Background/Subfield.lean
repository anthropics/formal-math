/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Text.Three.Rounding
public import QL.Tactic.Small

/-! # Subfields of `ℝ`: numbers, vectors and matrices over `K` as real ones -/

public section

namespace QL.P02

variable {K : Type} [Field K] [LinearOrder K] [Emb K]

@[simp] theorem re_lt_re {x y : K} : re x < re y ↔ x < y := Emb.mono.lt_iff_lt
@[simp] theorem re_le_re {x y : K} : re x ≤ re y ↔ x ≤ y := Emb.mono.le_iff_le
@[simp] theorem re_pos {x : K} : 0 < re x ↔ 0 < x := by rw [← re_lt_re (y := x), map_zero]
@[simp] theorem re_nonneg {x : K} : 0 ≤ re x ↔ 0 ≤ x := by rw [← re_le_re (y := x), map_zero]
@[simp] theorem re_abs (x : K) : re |x| = |re x| := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (re_nonneg.2 h)]
  · rw [abs_of_nonpos h, map_neg, abs_of_nonpos (by simpa using re_le_re.2 h)]
@[simp] theorem re_max (x y : K) : re (max x y) = max (re x) (re y) := Emb.mono.monotone.map_max
@[simp] theorem re_min (x y : K) : re (min x y) = min (re x) (re y) := Emb.mono.monotone.map_min
@[simp] theorem re_ofScientific (a : ℕ) (b : Bool) (c : ℕ) :
    re (OfScientific.ofScientific a b c : K) = OfScientific.ofScientific a b c := by
  rw [← Rat.cast_ofScientific, map_ratCast, Rat.cast_ofScientific]
@[simp] theorem re_real (x : ℝ) : re x = x := rfl
@[simp] theorem re_rat (x : ℚ) : re x = x := rfl
theorem ceil_re [FloorRing K] (x : K) : ⌈re x⌉₊ = ⌈x⌉₊ := Nat.map_ceil Emb.hom Emb.mono x
theorem floor_re [FloorRing K] (x : K) : ⌊re x⌋ = ⌊x⌋ := Int.map_floor Emb.hom Emb.mono x
@[simp] theorem vecK_apply {ι : Type} (x : ι → K) (i) : vecK x i = re (x i) := rfl
theorem vecK_add {ι : Type} (x y : ι → K) : vecK (x + y) = vecK x + vecK y := by ext; simp
theorem vecK_sub {ι : Type} (x y : ι → K) : vecK (x - y) = vecK x - vecK y := by ext; simp
theorem vecK_smul {ι : Type} (c : K) (x : ι → K) : vecK (c • x) = re c • vecK x := by ext; simp
@[simp] theorem vecK_zero {ι : Type} : vecK (0 : ι → K) = 0 := by ext; simp
theorem inner_vecK {ι : Type} [Fintype ι] (x y : ι → K) : inner ℝ (vecK x) (vecK y) = re (x ⬝ᵥ y) := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]
theorem norm_vecK_sq {ι : Type} [Fintype ι] (x : ι → K) : ‖vecK x‖ ^ 2 = re (x ⬝ᵥ x) := by
  rw [← inner_vecK, real_inner_self_eq_norm_sq]

theorem isUnit_det_re {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι K} (h : IsUnit A.det) :
    IsUnit (A.map re).det := RingHom.map_det re A ▸ h.map re

theorem re_intCast {ι κ : Type} (U : Matrix ι κ ℤ) : (U.map (↑) : Matrix ι κ K).map re = U.map (↑) := by
  ext
  simp

end QL.P02
