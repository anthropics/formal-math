/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Num.App.Basic
public import QL.Num.Special.Exp
public import QL.Num.Special.Trig
public import QLStatement.Base.Math.Series
import QL.Num.App.PartialSums
import QL.Num.Special.Choose
import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Real numbers given by formulas: the elementary functions -/

public noncomputable section

open Real Finset

namespace QL.HasApp

/-! ## Exponential and logarithm -/

variable (x y : ℝ)

/-- The exponential series; for the precision `k`, an argument below `-k` is replaced by `-k`. -/
instance expRat (q : ℚ) : HasApp (exp q) :=
  rounded ⟨fun k => expSeries (6 * ⌈|Max.max q (-(k + 1))|⌉₊ + (k + 1) + 1) (Max.max q (-(k + 1))), fun k => by
    exact abs_sub_le_half_pow (abs_expSeries_sub_le (mod_cast Nat.le_ceil _) _)
      (by simpa using abs_exp_max_sub_le q (k + 1))⟩

instance (priority := low) exp [HasApp x] : HasApp (exp x) :=
  ⟨_, extend x Real.exp (· + 2 * (natAbove x + 1)) fun k a near => by
    have slope {y : ℝ} (h : y ≤ x + 1) : Real.exp y ≤ 2 ^ (2 * (natAbove x + 1)) :=
      (exp_le_exp.2 (by push_cast; linarith [le_natAbove x])).trans (exp_natCast_le_two_pow _)
    have upper := (abs_le.1 (near.trans (half_pow_le_one _))).2
    grw [abs_exp_sub_exp_le (slope (by linarith)) (slope (by linarith)), near, mul_comm, half_pow_add]⟩

instance logRat (q : ℚ) : HasApp (log q) where
  seq k := if q = 0 then 0 else lnWithin k |q|
  spec k := by
    split
    · simp [*]
    · simpa using abs_lnWithin_sub_le k (abs_pos.2 ‹_›)

instance logNat (n : ℕ) : HasApp (log n) := logRat n

instance logOfNat (c : ℕ) [c.AtLeastTwo] : HasApp (log ofNat(c)) := logNat c

instance (priority := low) log [HasApp x] : HasApp (log x) :=
  on (x ≠ 0) _ fun h => extend x Real.log (· + (expBelow x + 1)) fun k a near => by
    replace near := (abs_abs_sub_abs_le_abs_sub ..).trans near
    have small := half_pow_le (K := ℝ) (Nat.le_add_left (expBelow x + 1) k)
    have below := (half_pow_succ_add _).trans_le (expBelow_le h)
    have pos : (0 : ℝ) < 2⁻¹ ^ (expBelow x + 1) := by positivity
    rw [← log_abs, ← log_abs x]
    refine (abs_log_sub_log_le pos (by linarith [abs_le.1 near]) (by linarith)).trans ?_
    rwa [div_le_iff₀ pos, ← pow_add]

instance logb [HasApp (Real.log x)] [HasApp (Real.log y)⁻¹] : HasApp (logb y x) := div ..

instance rpow [HasApp (Real.log x)] [HasApp y] : HasApp (x ^ y) := ofImp (0 < x) fun h => (rpow_def_of_pos h y).symm

/-! ## Trigonometric functions -/

variable [HasApp x]

/-- The series of the arctangent. -/
@[expose, implicit_reducible] def arctanSmall (h : |x| ≤ 2⁻¹) : HasApp (arctan x) :=
  series (fun j => (-1) ^ j * x ^ (2 * j + 1) / (2 * j + 1 : ℕ)) 0 (by exact hasSum_arctan (h.trans_lt two_inv_lt_one))
    fun j _ => by
      rw [abs_div, abs_mul, abs_neg_one_pow, one_mul, abs_pow, Nat.abs_cast]
      calc _ ≤ |x| ^ (2 * j + 1) := div_le_self (by positivity) (by simp)
        _ ≤ 2⁻¹ ^ (2 * j + 1) := by gcongr
        _ ≤ 2⁻¹ ^ j := half_pow_le (by omega)

instance arctan : HasApp (arctan x) :=
  haveI := arctanSmall (tanHalf (tanHalf x)) (by linarith [abs_tanHalf_le_one x, abs_tanHalf_le_half (tanHalf x)])
  ofEq (x := 2 * (2 * Real.arctan (tanHalf (tanHalf x)))) (by rw [← arctan_eq_two_mul, ← arctan_eq_two_mul])

instance pi : HasApp π :=
  haveI := arctanSmall 2⁻¹ (by norm_num [abs_le])
  haveI := arctanSmall 3⁻¹ (by norm_num [abs_le])
  ofEq (x := 4 * (Real.arctan 2⁻¹ + Real.arctan 3⁻¹)) (by rw [arctan_inv_2_add_arctan_inv_3]; ring)

/-- The argument, reduced modulo `2 π`. -/
abbrev modTwoPi : ℝ := x - round (app (x / (2 * π)) 0) * (2 * π)

instance cos : HasApp (cos x) :=
  haveI : HasApp (Real.cos (modTwoPi x)) :=
    series (fun j => (-1) ^ j * modTwoPi x ^ (2 * j) / (2 * j).factorial) 36 (by exact hasSum_cos _) fun j _ => by
      have small : |modTwoPi x| ≤ 12 := by
        simpa using abs_sub_round_two_pi ((app_spec (x / (2 * π)) 0).trans_eq (pow_zero _))
      rw [mul_div_assoc, abs_mul, abs_neg_one_pow, one_mul]
      exact (abs_pow_div_factorial_le (by num)).trans (half_pow_le (by omega))
  ofEq (x := Real.cos (modTwoPi x)) (cos_sub_int_mul_two_pi x _)

instance sin : HasApp (sin x) := ofEq (cos_pi_div_two_sub x)

/-- The arcsine by the arctangent. -/
@[expose, implicit_reducible] def arcsinUnit (h : |x| ≤ 1) : HasApp (arcsin x) := ofEq (arcsin_eq_two_mul h).symm

instance arcsin : HasApp (arcsin x) :=
  haveI := arcsinUnit _ (abs_le.2 (Set.projIcc (-1) 1 (neg_le_self zero_le_one) x).2)
  ofEq (arcsin_projIcc x)

instance arccos : HasApp (arccos x) := inferInstanceAs (HasApp (π / 2 - Real.arcsin x))

end QL.HasApp
