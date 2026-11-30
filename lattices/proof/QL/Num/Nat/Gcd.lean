/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.Nat.Size
import Mathlib.Data.Nat.Size

/-! # Greatest common divisors: Euclid's algorithm and the size of its numbers -/

public section

namespace Nat

theorem gcd_le_max (x y : ℕ) : x.gcd y ≤ max x y := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  · exact le_max_of_le_left (gcd_le_left y hx.pos)

/-- A step of Euclid's algorithm removes a digit, unless it only swaps the two numbers. -/
theorem euclid_measure_lt {x : ℕ} (hx : x ≠ 0) (y : ℕ) :
    (y % x).size + x.size + (if x < y % x then 1 else 0) < x.size + y.size + if y < x then 1 else 0 := by
  have rest_lt : y % x < x := mod_lt y hx.pos
  by_cases swap : y < x
  · simp [swap, mod_eq_of_lt swap, swap.le, add_comm]
  · have rest_le : y % x ≤ y - x := (mod_eq_sub_mod (not_lt.1 swap)).trans_le (mod_le ..)
    have digits_le : (y % x).size ≤ (y / 2).size := size_le_size (by omega)
    have half : (y / 2).size + 1 = y.size := size_div_two (by omega)
    rw [ite_eq_right swap, ite_eq_right rest_lt.not_gt]
    omega

theorem xgcdAux_eq (r r' : ℕ) (s t s' t' : ℤ) : r.xgcdAux s t r' s' t' =
    (r.gcd r', r.gcdA r' * s + r.gcdB r' * s', r.gcdA r' * t + r.gcdB r' * t') := by
  induction r using Nat.strong_induction_on generalizing r' s t s' t' with
  | _ r ih =>
    rcases r.eq_zero_or_pos with rfl | hr
    · simp
    have e := Nat.xgcdAux_val r r'
    rw [Nat.xgcdAux_rec hr, ih _ (Nat.mod_lt _ hr)] at e ⊢
    simp only [Nat.gcdA, Nat.gcdB, ← (Prod.mk.inj e).2, (Prod.mk.inj e).1, Prod.mk.injEq, true_and]
    constructor <;> ring

theorem xgcd_eq {x : ℕ} (hx : x ≠ 0) (y : ℕ) : x.xgcd y =
    (((y % x).xgcd x).2 - (y / x : ℕ) * ((y % x).xgcd x).1, ((y % x).xgcd x).1) := by
  rw [Nat.xgcd, Nat.xgcdAux_rec hx.pos, xgcdAux_eq]
  simp [Nat.gcdA, Nat.gcdB]; ring

theorem natAbs_gcdA_gcdB (x y : ℕ) : (x.gcdA y).natAbs ≤ max y 1 ∧ (x.gcdB y).natAbs ≤ max x 1 := by
  induction x using Nat.strong_induction_on generalizing y with
  | _ x ih =>
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    obtain ⟨h, h'⟩ := ih _ (Nat.mod_lt y hx.pos) x
    rw [Nat.gcdA, Nat.gcdB, xgcd_eq hx]
    refine ⟨?_, h⟩
    rcases eq_or_ne (y % x) 0 with e | e
    · simp [e, Nat.xgcd]
    have := Nat.mod_add_div' y x
    have scaled : y / x * ((y % x).gcdA x).natAbs ≤ y / x * x := Nat.mul_le_mul_left _ (by omega)
    refine (Int.natAbs_sub_le _ _).trans ?_
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    simp only [Nat.gcdA, Nat.gcdB] at *
    omega

theorem _root_.List.foldr_lcm_dvd {l : List ℕ} {m : ℕ} : l.foldr lcm 1 ∣ m ↔ ∀ a ∈ l, a ∣ m := by
  induction l <;> simp [Nat.lcm_dvd_iff, *]

end Nat
