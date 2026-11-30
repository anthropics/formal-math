/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic
public import QL.Tactic.Num.Sign

/-! # The Gaussian function and its sums in a normed group -/

public section

namespace QL

open Real
open scoped InnerProductSpace Pointwise

variable {F E : Type*} [NormedAddCommGroup F] [NormedAddCommGroup E] {L : Submodule ℤ F} {s a : ℝ} {x y : F}

@[sign] theorem gaussianWeight_pos (s : ℝ) (y : F) : 0 < gaussianWeight s y := exp_pos _

@[simp] theorem gaussianWeight_zero (s : ℝ) : gaussianWeight s (0 : F) = 1 := by simp [gaussianWeight]

theorem gaussianWeight_le_one (s : ℝ) (x : F) : gaussianWeight s x ≤ 1 :=
  exp_le_one_iff.2 (by rw [neg_mul, neg_nonpos]; positivity)

@[simp] theorem gaussianWeight_neg (s : ℝ) (x : F) : gaussianWeight s (-x) = gaussianWeight s x := by
  rw [gaussianWeight, norm_neg, gaussianWeight]

theorem gaussianWeight_one (x : F) : gaussianWeight 1 x = exp (-π * ‖x‖ ^ 2) := by simp [gaussianWeight]

theorem gaussianWeight_inv (s : ℝ) (x : F) : gaussianWeight s⁻¹ x = exp (-π * (s * ‖x‖) ^ 2) := by
  rw [gaussianWeight, inv_pow, div_inv_eq_mul, mul_pow, mul_comm (s ^ 2)]

@[fun_prop] theorem continuous_gaussianWeight (s : ℝ) : Continuous (gaussianWeight s : F → ℝ) := by
  unfold gaussianWeight
  fun_prop

theorem gaussianWeight_eq_gaussianWeight {y : E} (ha : a ≠ 0) (h : ‖y‖ = |a| * ‖x‖) (s : ℝ) :
    gaussianWeight (a * s) y = gaussianWeight s x := by
  rw [gaussianWeight, gaussianWeight, h, mul_pow, mul_pow, sq_abs, mul_div_mul_left _ _ (pow_ne_zero 2 ha)]

theorem gaussianWeight_smul [NormedSpace ℝ F] (ha : a ≠ 0) (s : ℝ) (x : F) :
    gaussianWeight (a * s) (a • x) = gaussianWeight s x :=
  gaussianWeight_eq_gaussianWeight ha (norm_smul ..) s

theorem gaussianWeight_mul_exp (hs : 0 < s) (x : F) :
    gaussianWeight s x * exp (π * ‖x‖ ^ 2 / (2 * s ^ 2)) = gaussianWeight (√2 * s) x := by
  rw [gaussianWeight, gaussianWeight, ← exp_add, mul_pow, sq_sqrt two_pos.le]
  congr 1
  field

section
variable [InnerProductSpace ℝ F]

theorem gaussianWeight_add_of_inner_eq_zero (e : ⟪x, y⟫_ℝ = 0) (s : ℝ) :
    gaussianWeight s (x + y) = gaussianWeight s x * gaussianWeight s y := by
  rw [gaussianWeight, gaussianWeight, gaussianWeight, ← exp_add, norm_add_sq_real, e]
  congr 1
  ring

/-- Completing the square. -/
theorem gaussianWeight_mul_exp_inner (hs : 0 < s) (x y : F) :
    gaussianWeight s x * exp (2 * π * ⟪x, y⟫_ℝ / s) = exp (π * ‖y‖ ^ 2) * gaussianWeight s (x + -(s • y)) := by
  rw [gaussianWeight, gaussianWeight, ← exp_add, ← exp_add, ← sub_eq_add_neg, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, norm_of_nonneg hs.le]
  congr 1
  field

theorem gaussianWeight_add (s : ℝ) (x y : F) :
    gaussianWeight s (x + y) = gaussianWeight s x * gaussianWeight s y * exp (-(2 * π * ⟪x, y⟫_ℝ / s ^ 2)) := by
  simp only [gaussianWeight, ← exp_add, norm_add_sq_real]
  congr 1
  ring

theorem two_mul_gaussianWeight_mul_gaussianWeight_le (s : ℝ) (x y : F) :
    2 * (gaussianWeight s x * gaussianWeight s y) ≤ gaussianWeight s (x + y) + gaussianWeight s (x - y) := by
  rw [sub_eq_add_neg, gaussianWeight_add, gaussianWeight_add, gaussianWeight_neg, inner_neg_right, mul_neg, neg_div,
    neg_neg, ← mul_add, mul_comm]
  generalize 2 * π * ⟪x, y⟫_ℝ / s ^ 2 = t
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp t, add_one_le_exp (-t)])
    (mul_pos (gaussianWeight_pos ..) (gaussianWeight_pos ..)).le

/-- The parallelogram law. -/
theorem gaussianWeight_mul_gaussianWeight (hs : 0 < s) (x y : F) :
    gaussianWeight s x * gaussianWeight s y = gaussianWeight (√2 * s) (x + y) * gaussianWeight (√2 * s) (x - y) := by
  simp only [gaussianWeight, ← exp_add]
  congr 1
  have := parallelogram_law_with_norm ℝ x y
  rw [mul_pow, sq_sqrt zero_le_two]
  field_simp
  nlinarith

/-- Completing the square: `ρ_a(x) ρ_b(y - x) = ρ_c(y) ρ_(ab/c)(x - (a/c)² y)` for `c² = a² + b²`. -/
theorem gaussianWeight_mul_gaussianWeight_sub {a b c : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (h : c ^ 2 = a ^ 2 + b ^ 2)
    (x y : F) :
    gaussianWeight a x * gaussianWeight b (y - x) =
      gaussianWeight c y * gaussianWeight (a * b / c) (x - (a ^ 2 / c ^ 2) • y) := by
  have : a ^ 2 + b ^ 2 ≠ 0 := by positivity
  simp only [gaussianWeight, ← exp_add, norm_sub_sq_real, norm_smul, real_inner_smul_right, real_inner_comm x, div_pow,
    mul_pow, norm_eq_abs, sq_abs, h]
  congr 1
  field

end

/-! ## Masses -/

@[sign] theorem gaussianMass_nonneg (s : ℝ) (Z : Set F) : 0 ≤ gaussianMass s Z :=
  tsum_nonneg fun _ => (gaussianWeight_pos _ _).le

@[simp] theorem rhoCoset_zero (s : ℝ) (L : Submodule ℤ F) : rhoCoset s L 0 = gaussianMass s (L : Set F) := by
  simp [rhoCoset, gaussianMass]

theorem gaussianMass_vadd (s : ℝ) (L : Submodule ℤ F) (c : F) :
    gaussianMass s (c +ᵥ (L : Set F)) = rhoCoset s L c := by
  rw [gaussianMass, rhoCoset, ← Set.image_vadd, tsum_image _ (AddAction.injective c).injOn]
  simp only [vadd_eq_add, add_comm c]
  rfl

@[sign]
theorem rhoCoset_nonneg (s : ℝ) (L : Submodule ℤ F) (c : F) : 0 ≤ rhoCoset s L c :=
  tsum_nonneg fun _ => (gaussianWeight_pos ..).le

theorem rhoCoset_add_mem (hx : x ∈ L) (s : ℝ) (c : F) : rhoCoset s L (c + x) = rhoCoset s L c := by
  rw [rhoCoset, rhoCoset, ← (Equiv.addRight (⟨x, hx⟩ : L)).tsum_eq fun y : L => gaussianWeight s (y + c)]
  simp [add_comm, add_left_comm]

@[simp] theorem rhoCoset_neg (s : ℝ) (L : Submodule ℤ F) (c : F) : rhoCoset s L (-c) = rhoCoset s L c := by
  rw [rhoCoset, ← (Equiv.neg L).tsum_eq]
  exact tsum_congr fun y => by rw [Equiv.neg_apply, Submodule.coe_neg, ← neg_add, gaussianWeight_neg]

theorem gaussianMass_sub_mem (s : ℝ) (L : Submodule ℤ F) (c : F) : gaussianMass s {y | y - c ∈ L} = rhoCoset s L c := by
  rw [← gaussianMass_vadd]
  exact congrArg _ (Set.ext fun y => by simp [Set.mem_vadd_set_iff_neg_vadd_mem, neg_add_eq_sub])

@[simp] theorem gaussianMass_empty (s : ℝ) : gaussianMass s (∅ : Set F) = 0 := by simp [gaussianMass]

@[simp] theorem gaussianMass_singleton (s : ℝ) (x : F) : gaussianMass s {x} = gaussianWeight s x :=
  tsum_singleton x (gaussianWeight s)

/-- A map that multiplies the norms by `a` carries the mass of width `s` to the mass of width `a s`. -/
theorem gaussianMass_image {f : F → E} {Z : Set F} (ha : a ≠ 0) (inj : Set.InjOn f Z) (h : ∀ x ∈ Z, ‖f x‖ = |a| * ‖x‖)
    (s : ℝ) : gaussianMass (a * s) (f '' Z) = gaussianMass s Z := by
  rw [gaussianMass, tsum_image _ inj]
  exact tsum_congr fun x => gaussianWeight_eq_gaussianWeight ha (h x x.2) s

/-- Gaussian functions of all widths are summable over the points `w i`. -/
@[expose] def GaussPoints {ι : Type*} (w : ι → F) : Prop := ∀ s > 0, Summable fun i => gaussianWeight s (w i)

end QL
