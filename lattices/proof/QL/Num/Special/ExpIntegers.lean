/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import QL.Num.Logs.Basic
import QL.Num.Rat.Denominator

/-! # The distance of `e^l` from the integers

Hermite's integrals `∫₀ˡ (x (l - x))^k eˣ dx / k!` are small integer combinations of `e^l` and `1`; so `e^l` is not too
close to an integer. -/

open intervalIntegral
open scoped Nat

namespace Real

variable {l : ℕ}

/-- Hermite's integral. -/
private noncomputable def hermite (l k : ℕ) : ℝ := (∫ x in (0 : ℝ)..l, (x * (l - x)) ^ k * exp x) / k !

/-- The solution of the recurrence of the integrals with the initial values `a` and `b`. -/
private def coeff (l : ℕ) (a b : ℤ) : ℕ → ℤ
  | 0 => a
  | 1 => b
  | k + 2 => l ^ 2 * coeff l a b k - (4 * k + 6) * coeff l a b (k + 1)

private theorem hasDerivAt_mul_sub (x : ℝ) : HasDerivAt (fun x : ℝ => x * (l - x)) (l - 2 * x) x := by
  convert (hasDerivAt_id' x).mul ((hasDerivAt_id' x).const_sub (l : ℝ)) using 1
  ring

private theorem hasDerivAt_sub_two_mul (x : ℝ) : HasDerivAt (fun x : ℝ => l - 2 * x) (-2) x := by
  simpa using ((hasDerivAt_id' x).const_mul 2).const_sub (l : ℝ)

private theorem hermite_zero : hermite l 0 = exp l - 1 := by simp [hermite]

private theorem hermite_one : hermite l 1 = (l - 2) * exp l + (l + 2) := by
  have deriv (x : ℝ) : HasDerivAt (fun x : ℝ => (x * (l - x) - (l - 2 * x) - 2) * exp x) (x * (l - x) * exp x) x := by
    have factor := ((hasDerivAt_mul_sub (l := l) x).fun_sub (hasDerivAt_sub_two_mul (l := l) x)).sub_const 2
    convert factor.fun_mul (hasDerivAt_exp x) using 1
    ring
  rw [hermite]
  simp only [pow_one]
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => deriv x) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

/-- Two integrations by parts. -/
private theorem hermite_add_two (k : ℕ) :
    hermite l (k + 2) = l ^ 2 * hermite l k - (4 * k + 6) * hermite l (k + 1) := by
  let f (x : ℝ) : ℝ := x * (l - x)
  have deriv (x : ℝ) : HasDerivAt (fun x => (f x ^ (k + 2) - (k + 2) * (f x ^ (k + 1) * (l - 2 * x))) * exp x)
      (f x ^ (k + 2) * exp x - ((k + 2) * (k + 1) * l ^ 2 * (f x ^ k * exp x) -
        (k + 2) * (4 * k + 6) * (f x ^ (k + 1) * exp x))) x := by
    have power (j : ℕ) := (hasDerivAt_mul_sub (l := l) x).fun_pow j
    have second := ((power (k + 1)).fun_mul (hasDerivAt_sub_two_mul (l := l) x)).const_mul (k + 2 : ℝ)
    convert ((power (k + 2)).fun_sub second).fun_mul (hasDerivAt_exp x) using 1
    simp only [f, Nat.add_succ_sub_one]
    push_cast
    ring
  have int (j : ℕ) : IntervalIntegrable (fun x => f x ^ j * exp x) MeasureTheory.volume 0 l :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have parts := integral_eq_sub_of_hasDerivAt (a := 0) (b := l) (fun x _ => deriv x)
    ((int _).sub (((int _).const_mul _).sub ((int _).const_mul _)))
  rw [integral_sub (int _) (((int _).const_mul _).sub ((int _).const_mul _)),
    integral_sub ((int _).const_mul _) ((int _).const_mul _), integral_const_mul, integral_const_mul] at parts
  simp only [f, sub_self, mul_zero, zero_mul, ne_eq, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false,
    not_false_eq_true, zero_pow, sub_eq_zero] at parts
  simp only [hermite, parts, Nat.factorial_succ]
  push_cast
  field

private theorem hermite_eq (k : ℕ) : hermite l k = coeff l 1 (l - 2) k * exp l + coeff l (-1) (l + 2) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [hermite_zero, coeff, sub_eq_add_neg]
  | one => simp [hermite_one, coeff]
  | more k ih ih' =>
    rw [hermite_add_two, ih, ih', coeff, coeff]
    push_cast
    ring

/-- Two consecutive combinations are independent. -/
private theorem coeff_det (k : ℕ) : coeff l 1 (l - 2) k * coeff l (-1) (l + 2) (k + 1) -
    coeff l 1 (l - 2) (k + 1) * coeff l (-1) (l + 2) k = (-l ^ 2) ^ k * (2 * l) := by
  induction k with
  | zero => simp [coeff]; ring
  | succ k ih =>
    rw [coeff, coeff, pow_succ _ k, mul_right_comm _ (-_), ← ih]
    ring

private theorem abs_coeff_le (k : ℕ) : |coeff l 1 (l - 2) k| ≤ (l ^ 2 + 4 * k) ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [coeff]
  | one =>
    rw [coeff, abs_le, pow_one, Nat.cast_one]
    constructor <;> nlinarith [sq_nonneg (l - 1 : ℤ)]
  | more k ih ih' =>
    have one_le : (1 : ℤ) ≤ l ^ 2 + 4 * (k + 2) := by nlinarith [sq_nonneg (l : ℤ)]
    calc |coeff l 1 (l - 2) (k + 2)|
        ≤ l ^ 2 * |coeff l 1 (l - 2) k| + (4 * k + 6) * |coeff l 1 (l - 2) (k + 1)| := by
          rw [coeff]
          exact (abs_sub _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (by positivity),
            abs_of_nonneg (a := 4 * (k : ℤ) + 6) (by positivity)])
      _ ≤ l ^ 2 * (l ^ 2 + 4 * (k + 2)) ^ (k + 1) + 4 * (k + 2) * (l ^ 2 + 4 * (k + 2)) ^ (k + 1) := by
          gcongr
          · exact ih.trans ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans
              (pow_le_pow_right₀ one_le k.le_succ))
          · linarith
          · exact ih'.trans (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _)
      _ = _ := by push_cast; ring

private theorem abs_hermite_le {k : ℕ} (hk : 8 * l ^ 2 ≤ k) (hl : 1 ≤ l) : |hermite l k| ≤ 1 / 2 := by
  have integrand x (hx : x ∈ Set.uIoc (0 : ℝ) l) : ‖(x * (l - x)) ^ k * exp x‖ ≤ (l ^ 2) ^ k * exp l := by
    rw [Set.uIoc_of_le l.cast_nonneg] at hx
    have left : 0 ≤ l - x := sub_nonneg.2 hx.2
    rw [norm_of_nonneg (by have := hx.1; positivity), sq]
    gcongr
    exacts [mul_nonneg hx.1.le left, hx.2, sub_le_self _ hx.1.le, hx.2]
  have integral := norm_integral_le_of_norm_le_const integrand
  rw [sub_zero, Nat.abs_cast, norm_eq_abs] at integral
  calc |hermite l k| ≤ (l ^ 2) ^ k * exp l * l / k ! := by rw [hermite, abs_div, Nat.abs_cast]; gcongr
    _ ≤ 1 / 2 := by logs [pow_div_factorial_le_exp (2 * l ^ 2) (by positivity) k]

/-- For `l ≥ 1` the number `e^l` is not too close to an integer. -/
public theorem one_le_mul_abs_exp_sub (hl : 1 ≤ l) (n : ℤ) :
    1 ≤ 2 * (37 * l ^ 2) ^ (8 * l ^ 2 + 1) * |exp l - n| := by
  obtain ⟨k, hk, hk', ne⟩ : ∃ k, 8 * l ^ 2 ≤ k ∧ k ≤ 8 * l ^ 2 + 1 ∧
      coeff l 1 (l - 2) k * n + coeff l (-1) (l + 2) k ≠ 0 := by
    by_contra! zero
    have det := coeff_det (l := l) (8 * l ^ 2)
    rw [eq_neg_of_add_eq_zero_right (zero _ le_rfl (by omega)), eq_neg_of_add_eq_zero_right (zero _ (by omega) le_rfl)]
      at det
    have : (-(l : ℤ) ^ 2) ^ (8 * l ^ 2) * (2 * l) ≠ 0 := by simp; omega
    exact this (det.symm.trans (by ring))
  have coeff_le : |(coeff l 1 (l - 2) k : ℝ)| ≤ (37 * l ^ 2) ^ (8 * l ^ 2 + 1) :=
    calc |(coeff l 1 (l - 2) k : ℝ)| ≤ (l ^ 2 + 4 * k) ^ k := mod_cast abs_coeff_le k
      _ ≤ _ := by logs [l ^ 2 + 4 * k ≤ 37 * l ^ 2]
  have integer : (1 : ℝ) ≤ |hermite l k - coeff l 1 (l - 2) k * (exp l - n)| := by
    have value : hermite l k - coeff l 1 (l - 2) k * (exp l - n) =
        (coeff l 1 (l - 2) k * n + coeff l (-1) (l + 2) k : ℤ) := by
      rw [hermite_eq, Int.cast_add, Int.cast_mul]
      ring
    exact value ▸ one_le_abs_intCast ne
  have triangle := abs_sub (hermite l k) (coeff l 1 (l - 2) k * (exp l - n))
  rw [abs_mul] at triangle
  linarith [abs_hermite_le hk hl, mul_le_mul_of_nonneg_right coeff_le (abs_nonneg (exp l - n))]

end Real
