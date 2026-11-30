/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Subgauss.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import QL.Analysis.Measure.Integrable
import QL.Num.Logs.Basic
import QL.Num.Special.Exp

/-! # Subgaussian random vectors: even moments, by the series of `cosh` -/

public section

namespace QL.Subgauss

open Module Real MeasureTheory
open scoped InnerProductSpace

variable {F Ω : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → F} {s : ℝ}
  (h : Subgauss P X s) (hX : AEMeasurable X P) (hs : 0 < s)
include h hX

omit [IsProbabilityMeasure P] in
theorem integral_exp_le (y : F) : Integrable (fun ω => exp (2 * π * ⟪X ω, y⟫_ℝ)) P ∧
    ∫ ω, exp (2 * π * ⟪X ω, y⟫_ℝ) ∂P ≤ exp (π * s ^ 2 * ‖y‖ ^ 2) := by
  have bound := h y
  simp only [real_inner_comm (X _)] at bound
  exact integrable_and_integral_le (AEMeasurable.aestronglyMeasurable (by fun_prop)) (fun _ => (exp_pos _).le)
    (exp_pos _).le bound

omit [IsProbabilityMeasure P] in
private theorem cosh_le (y : F) (t : ℝ) : Integrable (fun ω => cosh (2 * π * t * ⟪X ω, y⟫_ℝ)) P ∧
    ∫ ω, cosh (2 * π * t * ⟪X ω, y⟫_ℝ) ∂P ≤ exp (π * (s * t) ^ 2 * ‖y‖ ^ 2) := by
  have one (t : ℝ) : Integrable (fun ω => exp (2 * π * t * ⟪X ω, y⟫_ℝ)) P ∧
      ∫ ω, exp (2 * π * t * ⟪X ω, y⟫_ℝ) ∂P ≤ exp (π * (s * t) ^ 2 * ‖y‖ ^ 2) := by
    simpa only [real_inner_smul_right, ← mul_assoc, norm_smul, mul_pow, norm_eq_abs, sq_abs] using
      h.integral_exp_le hX (t • y)
  obtain ⟨int_pos, le_pos⟩ := one t
  obtain ⟨int_neg, le_neg⟩ := one (-t)
  simp only [mul_neg, neg_mul, even_two, Even.neg_pow] at int_neg le_neg
  simp only [cosh_eq]
  exact ⟨(int_pos.add int_neg).div_const _, by rw [integral_div, integral_add int_pos int_neg]; linarith⟩

omit [IsProbabilityMeasure P] in
theorem integrable_inner_pow (y : F) :
    Integrable (fun ω => ⟪X ω, y⟫_ℝ ^ 2) P ∧ Integrable (fun ω => ⟪X ω, y⟫_ℝ ^ 4) P := by
  have i := (cosh_le h hX y (2 * π)⁻¹).1
  simp only [mul_inv_cancel₀ two_pi_pos.ne', one_mul] at i
  have below {k : ℕ} (even : Even k) (le : ∀ u : ℝ, u ^ k ≤ 24 * cosh u) : Integrable (fun ω => ⟪X ω, y⟫_ℝ ^ k) P :=
    (i.const_mul 24).mono' (AEMeasurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun ω => (norm_of_nonneg (even.pow_nonneg _)).trans_le (le _))
  refine ⟨below even_two fun u => ?_, below (by decide) fun u => ?_⟩
  · linarith [Real.quartic_le_cosh u, sq_nonneg u, show 0 ≤ u ^ 4 by positivity]
  · linarith [Real.quartic_le_cosh u, sq_nonneg u]

private theorem poly_le (y : F) (t : ℝ) : 1 + (2 * π * t) ^ 2 / 2 * ∫ ω, ⟪X ω, y⟫_ℝ ^ 2 ∂P +
    (2 * π * t) ^ 4 / 24 * ∫ ω, ⟪X ω, y⟫_ℝ ^ 4 ∂P ≤ exp (π * (s * t) ^ 2 * ‖y‖ ^ 2) := by
  obtain ⟨second, fourth⟩ := h.integrable_inner_pow hX y
  have j := (integrable_const (1 : ℝ)).add (second.const_mul ((2 * π * t) ^ 2 / 2))
  refine le_trans (le_of_eq ?_) ((integral_mono (j.add (fourth.const_mul ((2 * π * t) ^ 4 / 24))) (cosh_le h hX y t).1
    fun x => le_trans (le_of_eq ?_) (Real.quartic_le_cosh _)).trans (cosh_le h hX y t).2)
  · rw [integral_add' j (fourth.const_mul _), integral_add' (integrable_const _) (second.const_mul _),
      integral_const_mul, integral_const_mul]
    simp
  · simp only [Pi.add_apply]
    ring

theorem integral_inner_sq_le (y : F) : ∫ ω, ⟪X ω, y⟫_ℝ ^ 2 ∂P ≤ s ^ 2 * ‖y‖ ^ 2 / (2 * π) := by
  set r := π * s ^ 2 * ‖y‖ ^ 2
  have slope := ((hasDerivAt_mul_const (x := (0 : ℝ)) r).exp).tendsto_slope_zero_right
  rw [zero_mul, exp_zero, one_mul] at slope
  have : 2 * π ^ 2 * ∫ ω, ⟪X ω, y⟫_ℝ ^ 2 ∂P ≤ r := by
    refine ge_of_tendsto slope (eventually_nhdsWithin_of_forall fun z (hz : 0 < z) => ?_)
    have poly := poly_le h hX y √z
    have : 0 ≤ (2 * π * √z) ^ 4 / 24 * ∫ ω, ⟪X ω, y⟫_ℝ ^ 4 ∂P := by positivity
    rw [mul_pow _ √z 2, mul_pow s, sq_sqrt hz.le, show π * (s ^ 2 * z) * ‖y‖ ^ 2 = z * r by ring] at poly
    rw [zero_add, smul_eq_mul, le_inv_mul_iff₀ hz]
    linarith
  logs [r]

include hs in
/-- The fourth moment, from the exponential moment with `π (s t)² ‖y‖² = x`. -/
theorem integral_inner_pow_four_le_exp (y : F) {x : ℝ} (hx : 0 < x) :
    ∫ ω, ⟪X ω, y⟫_ℝ ^ 4 ∂P ≤ 6 * (exp x - 1) / x ^ 2 * (s ^ 2 * ‖y‖ ^ 2 / (2 * π)) ^ 2 := by
  rcases eq_or_ne y 0 with rfl | h0
  · simp
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ^ 2 = x / (π * s ^ 2 * ‖y‖ ^ 2) := ⟨_, sq_sqrt (by positivity)⟩
  have poly := poly_le h hX y t
  have dropped : 0 ≤ (2 * π * t) ^ 2 / 2 * ∫ ω, ⟪X ω, y⟫_ℝ ^ 2 ∂P := by positivity
  have coeff : (2 * π * t) ^ 4 / 24 = (6 / x ^ 2 * (s ^ 2 * ‖y‖ ^ 2 / (2 * π)) ^ 2)⁻¹ := by
    rw [mul_pow, show t ^ 4 = (t ^ 2) ^ 2 by ring, ht]
    field
  rw [mul_pow s, ht, show π * (s ^ 2 * (x / (π * s ^ 2 * ‖y‖ ^ 2))) * ‖y‖ ^ 2 = x by field_simp, coeff] at poly
  have fourth := (le_sub_iff_add_le'.2 poly).trans (show _ ≤ exp x - 1 by linarith)
  exact ((inv_mul_le_iff₀ (by positivity)).1 fourth).trans_eq (by ring)

include hs in
theorem integral_inner_pow_four_le (y : F) : ∫ ω, ⟪X ω, y⟫_ℝ ^ 4 ∂P ≤ 0.235 * s ^ 4 * ‖y‖ ^ 4 := by
  refine (h.integral_inner_pow_four_le_exp hX hs y (x := 1.6) (by norm_num)).trans ?_
  have pi_sq : 9.869 ≤ π ^ 2 := by nlinarith [pi_gt_d4]
  have factor : 6 * (exp 1.6 - 1) / 1.6 ^ 2 ≤ 0.235 * (2 * π) ^ 2 := by interval
  refine (mul_le_mul_of_nonneg_right factor (sq_nonneg _)).trans_eq ?_
  field_simp

omit [IsProbabilityMeasure P] in
include hs in
/-- All even moments, from the term of degree `2p` of `cosh` with `π (s t)² ‖y‖² = p`; compare
[LRR26, Lemma 2.1 (iv)]. -/
theorem integral_inner_pow_two_mul_le (y : F) {p : ℕ} (hp : 0 < p) :
    Integrable (fun ω => (2 * π * ⟪X ω, y⟫_ℝ) ^ (2 * p)) P ∧
      ∫ ω, (2 * π * ⟪X ω, y⟫_ℝ) ^ (2 * p) ∂P ≤ (2 * p).factorial * (exp 1 * π * s ^ 2 * ‖y‖ ^ 2 / p) ^ p := by
  have term (u : ℝ) : u ^ (2 * p) ≤ (2 * p).factorial * cosh u :=
    (div_le_iff₀' (by positivity)).1 (le_hasSum (hasSum_cosh u) p fun n _ => by rw [pow_mul]; positivity)
  have integrable : Integrable (fun ω => (2 * π * ⟪X ω, y⟫_ℝ) ^ (2 * p)) P :=
    ((cosh_le h hX y 1).1.const_mul _).mono' (AEMeasurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun ω => by
      simpa only [mul_one, norm_of_nonneg ((even_two_mul p).pow_nonneg _)] using term _)
  refine ⟨integrable, ?_⟩
  rcases eq_or_ne y 0 with rfl | h0
  · simp [hp.ne']
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ^ 2 = p / (π * s ^ 2 * ‖y‖ ^ 2) := ⟨_, sq_sqrt (by positivity)⟩
  obtain ⟨int_cosh, cosh_mean⟩ := cosh_le h hX y t
  have scaled : (t ^ 2) ^ p * ∫ ω, (2 * π * ⟪X ω, y⟫_ℝ) ^ (2 * p) ∂P ≤ (2 * p).factorial * exp 1 ^ p :=
    calc _ = ∫ ω, (t ^ 2) ^ p * (2 * π * ⟪X ω, y⟫_ℝ) ^ (2 * p) ∂P := (integral_const_mul ..).symm
      _ ≤ ∫ ω, (2 * p).factorial * cosh (2 * π * t * ⟪X ω, y⟫_ℝ) ∂P :=
          integral_mono (integrable.const_mul _) (int_cosh.const_mul _) fun ω => le_trans (by ring_nf; rfl) (term _)
      _ ≤ (2 * p).factorial * exp (π * (s * t) ^ 2 * ‖y‖ ^ 2) := by rw [integral_const_mul]; gcongr
      _ = _ := by rw [mul_pow s, ht, ← exp_nat_mul]; congr 2; field
  rw [ht, ← le_inv_mul_iff₀ (by positivity)] at scaled
  refine scaled.trans_eq ?_
  rw [mul_left_comm, ← inv_pow, ← mul_pow]
  congr 2
  field

include hs in
theorem integral_norm_pow_le [FiniteDimensional ℝ F] {W : Submodule ℝ F} (hW : ∀ᵐ ω ∂P, X ω ∈ W) :
    (Integrable (fun ω => ‖X ω‖ ^ 2) P ∧ ∫ ω, ‖X ω‖ ^ 2 ∂P ≤ finrank ℝ W * s ^ 2 / (2 * π)) ∧
      Integrable (fun ω => ‖X ω‖ ^ 4) P ∧ ∫ ω, ‖X ω‖ ^ 4 ∂P ≤ 0.235 * finrank ℝ W ^ 2 * s ^ 4 := by
  let b := stdOrthonormalBasis ℝ W
  have unit (j) : ‖(b j : F)‖ = 1 := b.orthonormal.1 j
  have e : (fun ω => ‖X ω‖ ^ 2) =ᵐ[P] fun ω => ∑ j, ⟪X ω, b j⟫_ℝ ^ 2 := hW.mono fun ω hω =>
    (b.sum_sq_inner_left ⟨X ω, hω⟩).symm
  have i (j) := h.integrable_inner_pow hX (b j)
  have int_sum := (integrable_finsetSum Finset.univ fun j _ => (i j).2).const_mul (finrank ℝ W : ℝ)
  have le : (fun ω => ‖X ω‖ ^ 4) ≤ᵐ[P] fun ω => finrank ℝ W * ∑ j, ⟪X ω, b j⟫_ℝ ^ 4 := e.mono fun ω hω => by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ⟪X ω, b j⟫_ℝ ^ 2)
    simp only [← hω, ← pow_mul, Finset.card_fin] at this
    exact this
  have int_fourth : Integrable (fun ω => ‖X ω‖ ^ 4) P := int_sum.mono' (AEMeasurable.aestronglyMeasurable (by fun_prop))
    (le.mono fun x hx => (norm_of_nonneg (by positivity)).trans_le hx)
  refine ⟨⟨(integrable_finsetSum _ fun j _ => (i j).1).congr e.symm, ?_⟩, int_fourth,
    (integral_mono_ae int_fourth int_sum le).trans ?_⟩
  · rw [integral_congr_ae e, integral_finsetSum _ fun j _ => (i j).1]
    refine (Finset.sum_le_sum fun j _ => h.integral_inner_sq_le hX (b j)).trans_eq ?_
    simp [unit, mul_div_assoc]
  · rw [integral_const_mul, integral_finsetSum _ fun j _ => (i j).2]
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h.integral_inner_pow_four_le hX hs (b j))
      (by positivity)).trans_eq ?_
    simp [unit]
    ring

end QL.Subgauss
