/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Roots
public import QL.Num.Round.Places
public import QL.Num.Real.Root
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import QL.Num.Rat.Denominator

/-! # Roots in integer arithmetic -/

public section

/-! ## Rounded down -/

theorem Nat.nthRoot_two (n : ℕ) : nthRoot 2 n = n.sqrt :=
  eq_of_forall_le_iff fun _ => by rw [le_nthRoot_iff two_ne_zero, le_sqrt']

namespace Real

open QL

variable {x : ℝ} {k : ℕ}

theorem natFloor_eq_nthRoot (hk : k ≠ 0) (hx : 0 ≤ x) : ⌊x⌋₊ = k.nthRoot ⌊x ^ k⌋₊ :=
  eq_of_forall_le_iff fun j => by
    rw [Nat.le_nthRoot_iff hk, Nat.le_floor_iff hx, Nat.le_floor_iff (pow_nonneg hx k), Nat.cast_pow,
      pow_le_pow_iff_left₀ j.cast_nonneg hx hk]

theorem nthRoot_natFloor_mem (hk : k ≠ 0) {q : ℚ} (hx : 0 ≤ x) (h : x ^ k = q) :
    k.nthRoot ⌊q⌋₊ ≤ x ∧ x < k.nthRoot ⌊q⌋₊ + 1 := by
  rw [← Rat.natFloor_cast (K := ℝ), ← h, ← natFloor_eq_nthRoot hk hx]
  exact ⟨Nat.floor_le hx, Nat.lt_floor_add_one x⟩

theorem natFloor_sqrt (x : ℝ) : ⌊√x⌋₊ = ⌊x⌋₊.sqrt := by
  rw [natFloor_eq_nthRoot two_ne_zero (sqrt_nonneg x), Nat.nthRoot_two, sq_sqrt', Nat.floor_mono.map_max,
    Nat.floor_zero, max_eq_left (Nat.zero_le _)]

theorem sqrt_natFloor_mem (q : ℚ) : ⌊q⌋₊.sqrt ≤ √q ∧ √q < ⌊q⌋₊.sqrt + 1 := by
  rw [← Rat.natFloor_cast (K := ℝ), ← natFloor_sqrt]
  exact ⟨Nat.floor_le (sqrt_nonneg _), Nat.lt_floor_add_one _⟩

/-- The root of a rational number, to `k` binary places. -/
theorem toPlaces_sqrt (k : ℕ) (q : ℚ) : toPlaces k √q = ((⌊q * 4 ^ k⌋₊.sqrt : ℚ) / 2 ^ k : ℚ) := by
  rw [toPlaces, ← Int.natCast_floor_eq_floor (by positivity), mul_comm, ← sqrt_four_pow_mul, natFloor_sqrt,
    ← Rat.natFloor_cast (K := ℝ), mul_comm]
  simp

end Real

/-! ## Rounded up -/

namespace QL

open Real

variable {k : ℕ} {q : ℚ}

theorem ceilSqrt_le_iff : ceilSqrt q ≤ k ↔ q ≤ k ^ 2 := by
  unfold ceilSqrt
  split_ifs with h
  · exact iff_of_true k.zero_le (h.trans (sq_nonneg _))
  · have := Nat.ceil_pos.2 (not_le.1 h)
    rw [Nat.succ_le_iff, Nat.sqrt_lt', ← Nat.cast_pow, ← Nat.ceil_le]
    omega

theorem ceilSqrt_eq (q : ℚ) : ceilSqrt q = ⌈√(q : ℝ)⌉₊ :=
  eq_of_forall_ge_iff fun k => by
    rw [ceilSqrt_le_iff, Nat.ceil_le, sqrt_le_left k.cast_nonneg]
    norm_cast

@[num ceilSqrt] theorem ceilSqrt_bounds (q : ℚ) : √q ≤ ceilSqrt q ∧ ceilSqrt q < √q + 1 :=
  ceilSqrt_eq q ▸ ⟨Nat.le_ceil _, Nat.ceil_lt_add_one (sqrt_nonneg _)⟩

@[sign] theorem ceilSqrt_pos (h : 0 < q) : 0 < ceilSqrt q := by rwa [ceilSqrt_eq, Nat.ceil_pos, sqrt_pos, Rat.cast_pos]

@[sign] theorem sqrtUp_pos (q : ℚ) : 0 < sqrtUp q := le_max_left 1 _

theorem sqrtUp_of_pos (h : 0 < q) : sqrtUp q = ceilSqrt q := max_eq_right (ceilSqrt_pos h)

/-- The formula by which `sqrtUp` is computed. -/
theorem sqrtUp_eq (q : ℚ) : sqrtUp q = (⌈q⌉₊ - 1).sqrt + 1 := by
  unfold sqrtUp ceilSqrt
  split_ifs with h
  · simp [Nat.ceil_eq_zero.2 h]
  · exact max_eq_right (Nat.succ_pos _)

theorem sqrtUp_le_iff : sqrtUp q ≤ k ↔ 0 < k ∧ q ≤ k ^ 2 := by
  rw [sqrtUp, max_le_iff, ceilSqrt_le_iff, Nat.succ_le_iff]

theorem isLeast_sqrtUp (q : ℚ) : IsLeast {n : ℕ | 0 < n ∧ q ≤ n ^ 2} (sqrtUp q) :=
  ⟨sqrtUp_le_iff.1 le_rfl, fun _ => sqrtUp_le_iff.2⟩

@[num sqrtUp] theorem sqrtUp_bounds (q : ℚ) : √q ≤ sqrtUp q ∧ sqrtUp q ≤ √q + 1 := by
  rw [sqrtUp, Nat.cast_max, Nat.cast_one]
  exact ⟨le_max_of_le_right (ceilSqrt_bounds q).1,
    max_le (le_add_of_nonneg_left (sqrt_nonneg _)) (ceilSqrt_bounds q).2.le⟩

theorem rootAbove_pos (L : ℚ) (a : ℕ) {p : ℕ} (hp : 0 < p) : 0 < rootAbove L a p := by
  unfold rootAbove
  positivity

/-- A positive root of `L` is at least `1 / L.den`. -/
private theorem one_le_root_mul_den {L : ℚ} {a : ℕ} {y : ℝ} (hy : 0 < y) (ha : a ≠ 0) (hL : y ^ a = L) :
    1 ≤ y * L.den := by
  have L_pos : (0 : ℝ) < L := hL ▸ pow_pos hy a
  have den_le : 1 ≤ (L : ℝ) * L.den := (inv_le_iff_one_le_mul₀ (mod_cast L.pos)).1
    ((Rat.inv_den_le_abs (mod_cast L_pos.ne')).trans_eq (abs_of_pos L_pos))
  refine (one_le_pow_iff_of_nonneg (by positivity) ha).1 (den_le.trans ?_)
  rw [mul_pow, hL]
  gcongr
  exact le_self_pow₀ (mod_cast L.pos) ha

theorem rootAbove_spec {L : ℚ} {a p : ℕ} {y : ℝ} (hy : 0 < y) (ha : 1 ≤ a) (hp : 1 ≤ p) (hL : y ^ a = L) :
    y < rootAbove L a p ∧ rootAbove L a p ≤ (1 + 1 / p) * y := by
  have one_le := one_le_root_mul_den hy (by omega) hL
  obtain ⟨root_le, lt_root⟩ := nthRoot_natFloor_mem (k := a) (by omega) (q := L * (L.den * p : ℕ) ^ a)
    (x := y * (L.den * p)) (by positivity) (by rw [mul_pow, hL]; norm_cast)
  have expand : (1 + 1 / p) * y * (L.den * p) = y * (L.den * p) + y * L.den := by field_simp
  unfold rootAbove
  push_cast at *
  rw [lt_div_iff₀ (by positivity), div_le_iff₀ (by positivity), expand]
  constructor <;> linarith

end QL
