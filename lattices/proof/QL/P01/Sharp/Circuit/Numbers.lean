/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P01.Pair.Spec
import QL.Data.Number.Rat
import QL.Num.Logs.Basic

/-! # The numbers `T_k(m, β)`; natural numbers that equal `T_k(m, 1)` and `x^(lg R)` up to a polynomial factor -/

public section

namespace QL.Sharp

open QL.Pair Real
open Iso (T)

variable {C C' k k' m m' β β' : ℕ}

theorem T_of_pos (hk : 1 ≤ k) : T C k m β = (k * m : ℝ) ^ (2 * logb 2 m) * β ^ C := by
  rw [T, ite_eq_right (by omega), Nat.cast_mul]

private theorem T_eq_max : T C k m β = max 1 (k * m : ℝ) ^ (2 * logb 2 m) * β ^ C := by
  obtain rfl | hk := k.eq_zero_or_pos
  · simp [T]
  obtain rfl | hm := m.eq_zero_or_pos
  · simp [T]
  rw [T_of_pos hk, max_eq_right (by exact_mod_cast Nat.mul_pos hk hm)]

theorem T_mono (hC : C ≤ C') (hk : k ≤ k') (hm : m ≤ m') (hβ : β ≤ β') (one_le : 1 ≤ β') :
    T C k m β ≤ T C' k' m' β' := by
  have hl := logb_natCast_mono hm
  have one_le' : (1 : ℝ) ≤ β' := mod_cast one_le
  rw [T_eq_max, T_eq_max]
  calc _ ≤ max 1 (k' * m' : ℝ) ^ (2 * logb 2 m) * β' ^ C := by gcongr
    _ ≤ _ := by gcongr; exact le_max_left ..

theorem pow_le_T : (β : ℝ) ^ C ≤ T C k m β := by
  rw [T_eq_max]
  exact le_mul_of_one_le_left (by positivity) (one_le_rpow (le_max_left ..) (by linarith [logb_natCast_nonneg m]))

/-- The last line of the proof of Theorem 38.3: `(k m)^(lg 144) ≤ poly(β)`. -/
theorem rpow_lg_144_le (hm : 1 ≤ m) (hk : 1 ≤ k) (hk' : k ≤ m + 1) : (k * m : ℝ) ^ logb 2 144 ≤ (2 * m ^ 2) ^ 8 := by
  logs [k * m ≤ 2 * m ^ 2]

/-- The last lines of Theorem 38.3 and of its proof: `T_(k,R) ≤ T_k(m, β)` for `R ≤ 144 m²`, with a larger constant. -/
theorem rpow_lg_mul_le_T (hm : 1 ≤ m) (hk : 1 ≤ k) (hk' : k ≤ m + 1) (hβ : m ≤ β) (two_le : 2 ≤ β) {R : ℝ}
    (hR : 0 < R) (hR' : R ≤ 144 * m ^ 2) : (k * m : ℝ) ^ logb 2 R * β ^ C ≤ T (C + 24) k m β := by
  have exponent : logb 2 R ≤ 2 * logb 2 m + logb 2 144 := by logs
  rw [T_of_pos hk]
  logs [rpow_lg_144_le hm hk hk']

theorem framesSteps_mono {R R' : ℝ} (hC : C ≤ C') (hC1 : 1 ≤ C') (hk : 1 ≤ k) (hm : 1 ≤ m) (hR1 : 1 ≤ R) (hR : R ≤ R')
    (hβ : 1 ≤ β) : 1 ≤ framesSteps C' m k R' β ∧ framesSteps C m k R β ≤ framesSteps C' m k R' β := by
  have hm' : (1 : ℝ) ≤ m := mod_cast hm
  have hC' : (1 : ℝ) ≤ C' := mod_cast hC1
  have hβ' : (1 : ℝ) ≤ β := mod_cast hβ
  have hkm : (1 : ℝ) ≤ k * m := mod_cast Nat.mul_pos hk hm
  have log_nonneg : 0 ≤ logb 2 (4 * m * R) := logb_nonneg one_lt_two (by nlinarith)
  have log_le : logb 2 (4 * m * R) ≤ logb 2 (4 * m * R') := by gcongr; norm_num
  have lg_nonneg : 0 ≤ logb 2 R := logb_nonneg one_lt_two hR1
  have lg_le : logb 2 R ≤ logb 2 R' := by gcongr; norm_num
  have one : 1 ≤ min ((m : ℝ) ^ 2 + 1) (C' * (k * m + √(k * m) * logb 2 (4 * m * R'))) := le_min (by nlinarith)
    (one_le_mul_of_one_le_of_one_le hC'
      (hkm.trans (le_add_of_nonneg_right (mul_nonneg (sqrt_nonneg _) (log_nonneg.trans log_le)))))
  exact ⟨one_le_mul_of_one_le_of_one_le (one_le_rpow one (by linarith)) (one_le_pow₀ hβ'),
    mul_le_mul ((rpow_le_rpow (by positivity) (by gcongr) (by positivity)).trans
      (rpow_le_rpow_of_exponent_le one (by gcongr))) (pow_le_pow_right₀ hβ' hC) (by positivity) (by positivity)⟩

/-- `(k m)^(2 ⌊lg m⌋)` -/
@[expose] def leadNat (k m : ℕ) : ℕ := (k * m) ^ (2 * Nat.log 2 m)

@[poly] theorem poly_leadNat {Γ : Ctx} {k m : Γ.ι → ℕ} (hk : Poly Γ k) (hm : Poly Γ m) :
    Poly Γ fun i => leadNat (k i) (m i) :=
  (hk.nat_mul hm).nat_pow (.un_mul (.const (UnaryNumber.mk 2)) ((Poly.const 2).un_log hm))

theorem leadNat_pos (hk : 1 ≤ k) : 1 ≤ leadNat k m := by
  obtain rfl | hm := m.eq_zero_or_pos
  exacts [le_rfl, Nat.one_le_pow _ _ (Nat.mul_pos hk hm)]

theorem leadNat_mono (hk : k ≤ k') (one_le : 1 ≤ k') (hm : m ≤ m') : leadNat k m ≤ leadNat k' m' := by
  obtain rfl | h := m.eq_zero_or_pos
  · exact leadNat_pos one_le
  · exact (Nat.pow_le_pow_left (Nat.mul_le_mul hk hm) _).trans
      (Nat.pow_le_pow_right (Nat.mul_pos one_le (h.trans_le hm)) (Nat.mul_le_mul_left 2 (Nat.log_mono_right hm)))

theorem T_eq_mul : T C k m β = T 0 k m 1 * β ^ C := by simp [T]

theorem T_zero_mono (hk : k ≤ k') : T 0 k m 1 ≤ T 0 k' m 1 := T_mono le_rfl hk le_rfl le_rfl le_rfl

theorem one_le_T_zero : 1 ≤ T 0 k m 1 := by simpa using pow_le_T (C := 0) (β := 1)

theorem leadNat_le (hk : 1 ≤ k) : leadNat k m ≤ T 0 k m 1 := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simpa [leadNat] using one_le_T_zero
  rw [T_of_pos hk]
  logs [leadNat]

theorem T_zero_le (hk : 1 ≤ k) (hm : 1 ≤ m) : T 0 k m 1 ≤ (k * m) ^ 2 * leadNat k m := by
  rw [T_of_pos hk]
  logs [leadNat]

theorem floor_T_le (hk : 1 ≤ k) (hm : 1 ≤ m) : ⌊T 0 k m 1⌋₊ ≤ (k * m) ^ 2 * (leadNat k m + 1) :=
  (Nat.floor_le_of_le (by exact_mod_cast T_zero_le hk hm)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- `x^⌊lg R⌋` -/
@[expose] def powLog (x : ℕ) (R : ℚ) : ℕ := x ^ Nat.log 2 ⌊R⌋₊

@[poly] theorem poly_powLog {Γ : Ctx} {x : Γ.ι → ℕ} {R : Γ.ι → ℚ} (hx : Poly Γ x) (hR : Poly Γ R) :
    Poly Γ fun i => powLog (x i) (R i) :=
  hx.nat_pow ((Poly.const 2).un_log hR.rat_natFloor)

variable {x : ℕ} {R : ℚ} (hx : 1 ≤ x) (hR : 1 ≤ R)
include hx hR

theorem powLog_le : powLog x R ≤ (x : ℝ) ^ logb 2 R := by logs [Nat.floor_pos.2 hR, powLog]

theorem le_mul_powLog : (x : ℝ) ^ logb 2 R ≤ x * powLog x R := by
  logs [Nat.lt_pow_succ_log_self one_lt_two ⌊R⌋₊, powLog]

theorem floor_le_powLog : ⌊(x : ℝ) ^ logb 2 R⌋₊ ≤ x * (powLog x R + 1) :=
  (Nat.floor_le_of_le (by exact_mod_cast le_mul_powLog hx hR)).trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

end QL.Sharp
