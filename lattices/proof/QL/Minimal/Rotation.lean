/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Cases
public import QLStatement.P01.Tables
public import Crypto.Spec.Solves
import QL.Machine.Runs.Markov
import QL.Minimal.Lift
import Crypto.Words.Memory

/-! # Theorem 1.1 in the words of `CryptoDefs` alone -/

public section

namespace QL.Minimal

open Crypto IntLat Matrix Real

/-- A Las Vegas program that is stopped at three times its expected time has succeeded with probability 2/3. -/
theorem two_thirds_le_outputProb {P : Prog Empty Empty} {ps input N m} {good : BitVec m → Prop}
    (vegas : LasVegasIn P ps input N good) {T : ℕ} (late : 3 * N ≤ T) :
    2 / 3 ≤ outputWeight P ps T input good := by
  have ratio : N / (T + 1) ≤ 1 / 3 := by rw [div_le_iff₀ (by positivity)]; linarith
  have same : outputWeight P ps T input (fun _ : BitVec m => True) = outputWeight P ps T input good :=
    congrArg List.sum (List.map_congr_left fun r hr => by
      by_cases zero : r.weight = 0
      · simp [zero]
      · simp [vegas.correct T r hr zero])
  linarith [vegas.one_sub_le T]

open Classical in
private theorem successProb_rotation (P : Prog Empty Empty) {m κ e : ℕ} (ps T)
    (G : (orthonormalBasisOfRotation m κ e).Inst) :
    (orthonormalBasisOfRotation m κ e).successProb P.withCoin ps T G = outputWeight P ps T (toWords G.1)
      fun U : MatrixInMemory (squareBits m κ ^ e) m m => IsUnit U.mat ∧ U.matᵀ * MatrixInMemory.mat G.1 * U.mat = 1 :=
  (successProb_withCoin P ps T G).trans (congrArg _ (funext fun _ => propext winScore_eq_one))

/-- The factor of `T(m, β)` that depends on the rank is at most `2^(64 ⌊lg m⌋²)`. -/
private theorem rank_factor_le {m : ℕ} (hm : 1 ≤ m) :
    (m : ℝ) ^ (4 * logb 2 m + 4 * logb 2 (logb 2 (4 * m))) ≤ 2 ^ (64 * m.log2 ^ 2) := by
  obtain rfl | two_le := hm.eq_or_lt
  · simp [one_le_pow₀]
  have pos : (0 : ℝ) < m := by positivity
  have one_le : 1 ≤ logb 2 m := by
    rw [le_logb_iff_rpow_le one_lt_two pos, rpow_one]; exact_mod_cast two_le
  have floor_pos : (1 : ℝ) ≤ m.log2 := mod_cast (Nat.le_log2 (by omega)).2 two_le
  have lt_floor : logb 2 m ≤ m.log2 + 1 := by
    rw [logb_le_iff_le_rpow one_lt_two pos]; exact_mod_cast Nat.lt_log2_self.le
  have four : logb 2 (4 * m) = 2 + logb 2 m := by
    rw [logb_mul (by norm_num) pos.ne', show (4 : ℝ) = 2 ^ 2 by norm_num, logb_pow, logb_self_eq_one one_lt_two]
    norm_num
  have twice : logb 2 (logb 2 (4 * m)) ≤ 2 + logb 2 m := by
    rw [four, logb_le_iff_le_rpow one_lt_two (by linarith), rpow_add two_pos, rpow_logb two_pos (by norm_num) pos]
    have small : logb 2 m ≤ m := by
      rw [logb_le_iff_le_rpow one_lt_two pos]; exact_mod_cast Nat.lt_two_pow_self.le
    have : (2 : ℝ) ≤ m := mod_cast two_le
    norm_num
    linarith
  calc _ = (2 : ℝ) ^ (logb 2 m * (4 * logb 2 m + 4 * logb 2 (logb 2 (4 * m)))) := by
        rw [rpow_mul zero_le_two, rpow_logb two_pos (by norm_num) pos]
    _ ≤ 2 ^ ((64 * m.log2 ^ 2 : ℕ) : ℝ) := by
        refine rpow_le_rpow_of_exponent_le one_le_two ?_
        push_cast
        nlinarith
    _ = _ := rpow_natCast ..

/-- The algorithm of Theorem 1.1, on tables of words, solves the minimal problem. -/
theorem solves_of_rotationsOnTables [Means] [Elimination] {P : Prog Empty Empty} {N C e}
    (h : RotationsOnTables P N e) (le : ∀ m β, 1 ≤ m → 8 * m ≤ β → N m β ≤ TT C m β) : ∀ m ≥ 1, ∀ κ ≥ 1,
      QuantumProgram.SolvesEveryInstance P.withCoin (orthonormalBasisOfRotation m κ e) [m, κ]
        (2 ^ ((C + 64) * m.log2 ^ 2) * squareBits m κ ^ (C + 64)) := by
  obtain ⟨_, h⟩ := h
  intro m hm κ hκ G
  have bits_eq : bits (toWords G.1) = squareBits m κ := by
    simp only [bits, length_toWords, words, squareBits, wordBits, Nat.mul_assoc]
    omega
  have large : 8 * m ≤ squareBits m κ := by
    have : 1 * m ≤ κ * (m * m) := Nat.mul_le_mul hκ (Nat.le_mul_self m)
    simp only [squareBits, wordBits, Nat.mul_assoc]
    omega
  have vegas := (h m κ hm hκ G.1 G.2).2.1.toLasVegasIn
  rw [bits_eq] at vegas
  rw [successProb_rotation]
  refine le_trans (by norm_num) (two_thirds_le_outputProb vegas ?_)
  generalize squareBits m κ = β at large
  have three_le : (3 : ℝ) ≤ β := mod_cast (by omega : 3 ≤ β)
  have expected : N m β ≤ 2 ^ (64 * m.log2 ^ 2) * β ^ C :=
    (le m β hm large).trans (mul_le_mul_of_nonneg_right (rank_factor_le hm) (by positivity))
  calc 3 * N m β ≤ 3 * (2 ^ (64 * m.log2 ^ 2) * β ^ C) := by gcongr
    _ ≤ β * (2 ^ (64 * m.log2 ^ 2) * β ^ C) := by gcongr
    _ = 2 ^ (64 * m.log2 ^ 2) * β ^ (C + 1) := by ring
    _ ≤ 2 ^ ((C + 64) * m.log2 ^ 2) * β ^ (C + 64) := by gcongr <;> linarith
    _ = _ := by norm_cast

end QL.Minimal
