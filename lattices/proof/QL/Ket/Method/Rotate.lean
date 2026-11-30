/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Ket.Operator.Mirror
public import QL.Ket.State.Weight

/-! # Amplitude amplification: two reflections make a rotation of the plane of the good and the bad part -/

public noncomputable section

namespace QL.Ket

open Crypto.Quantum Matrix Real

variable {A : Type} (χ : A → Bool) {s : A → ℂ}

/-- The part of `ψ` on which `χ` has the value `b`. -/
@[expose] def sift (b : Bool) (ψ : A → ℂ) : A → ℂ := fun a => if χ a = b then ψ a else 0

/-- The sign is changed where `χ` holds. -/
@[expose] def signs [DecidableEq A] : Matrix A A ℂ := diagonal fun a => if χ a then -1 else 1

variable [Fintype A]

theorem nsq_sift (b : Bool) (ψ : A → ℂ) : nsq (sift χ b ψ) = weight ψ {a | χ a = b} := by
  simp only [nsq, weight, Finset.sum_filter, sift]
  exact Finset.sum_congr rfl fun a _ => by by_cases h : χ a = b <;> simp [h]

theorem sum_nsq_sift (ψ : A → ℂ) : ∑ b, nsq (sift χ b ψ) = nsq ψ := by
  simp only [nsq, sift]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => by cases χ a <;> simp

namespace Plane

/-- The angle `θ` whose sine has the square `p`, the weight of the good part. -/
@[expose] def angle (s : A → ℂ) : ℝ := arcsin √(nsq (sift χ true s))

/-- `|g⟩`, or `0` if `p = 0` -/
@[expose] def good (s : A → ℂ) : A → ℂ := ((sin (angle χ s) : ℝ) : ℂ)⁻¹ • sift χ true s

/-- `|b⟩`, or `0` if `p = 1` -/
@[expose] def bad (s : A → ℂ) : A → ℂ := ((cos (angle χ s) : ℝ) : ℂ)⁻¹ • sift χ false s

/-- `x |g⟩ + y |b⟩` -/
@[expose] def plane (s : A → ℂ) (x y : ℝ) : A → ℂ := (x : ℂ) • good χ s + (y : ℂ) • bad χ s

variable {χ}

theorem sin_sq_angle (hs : nsq s = 1) : sin (angle χ s) ^ 2 = nsq (sift χ true s) := by
  have := sum_nsq_sift χ s
  rw [Fintype.sum_bool] at this
  rw [angle, sin_arcsin ((neg_one_lt_zero.le).trans (sqrt_nonneg _))
    (sqrt_le_one.2 (by linarith [nsq_nonneg (sift χ false s)])), sq_sqrt (nsq_nonneg _)]

theorem cos_sq_angle (hs : nsq s = 1) : cos (angle χ s) ^ 2 = nsq (sift χ false s) := by
  have := sum_nsq_sift χ s
  rw [Fintype.sum_bool] at this
  rw [cos_sq', sin_sq_angle hs]; linarith

theorem plane_angle (hs : nsq s = 1) : plane χ s (sin (angle χ s)) (cos (angle χ s)) = s := by
  have inv {c : ℝ} {v : A → ℂ} (h : c ^ 2 = nsq v) : (c : ℂ) • (c : ℂ)⁻¹ • v = v := by
    obtain rfl | hc := eq_or_ne c 0
    · simp [nsq_eq_zero_iff.1 (h.symm.trans (by simp))]
    · exact smul_inv_smul₀ (mod_cast hc) v
  rw [plane, good, bad, inv (sin_sq_angle hs), inv (cos_sq_angle hs)]
  ext a; cases h : χ a <;> simp [sift, h]

theorem braket_plane (hs : nsq s = 1) (x y : ℝ) :
    braket s (plane χ s x y) = (x * sin (angle χ s) + y * cos (angle χ s) : ℝ) := by
  have part (b : Bool) : braket s (sift χ b s) = nsq (sift χ b s) := by
    rw [← braket_self]
    exact Finset.sum_congr rfl fun a _ => by by_cases h : χ a = b <;> simp [sift, h]
  simp only [plane, good, bad, braket_add_right, braket_smul_right, part, ← sin_sq_angle hs, ← cos_sq_angle hs]
  generalize sin (angle χ s) = a
  generalize cos (angle χ s) = b
  push_cast
  grind

theorem nsq_good (hs : nsq s = 1) (h : sin (angle χ s) ≠ 0) : nsq (good χ s) = 1 := by
  rw [good, nsq_smul, ← sin_sq_angle hs, norm_inv, Complex.norm_real, norm_eq_abs, inv_pow, sq_abs]; field_simp

theorem nsq_bad (hs : nsq s = 1) (h : cos (angle χ s) ≠ 0) : nsq (bad χ s) = 1 := by
  rw [bad, nsq_smul, ← cos_sq_angle hs, norm_inv, Complex.norm_real, norm_eq_abs, inv_pow, sq_abs]; field_simp

variable [DecidableEq A]

/-- `2 |s⟩⟨s| - 1` after the change of signs is the rotation by `2 θ`. -/
theorem rotate_plane (hs : nsq s = 1) (c φ : ℝ) :
    (-(mirror s * signs χ)) *ᵥ plane χ s (c * sin φ) (c * cos φ) =
      plane χ s (c * sin (φ + 2 * angle χ s)) (c * cos (φ + 2 * angle χ s)) := by
  have flip (x y : ℝ) : signs χ *ᵥ plane χ s x y = plane χ s (-x) y := by
    ext a; cases h : χ a <;> simp [signs, mulVec_diagonal, sift, plane, good, bad, h]
  rw [neg_mulVec, ← mulVec_mulVec, flip, mirror_mulVec, braket_plane hs, hs, sin_add, cos_add, sin_two_mul, cos_two_mul]
  nth_rw 4 [← plane_angle (χ := χ) hs]
  have := congrArg Complex.ofReal (sin_sq_add_cos_sq (angle χ s))
  generalize sin (angle χ s) = a at *
  generalize cos (angle χ s) = b at *
  simp only [plane]
  push_cast at this ⊢
  match_scalars
  · linear_combination (-2 * c * Complex.sin φ) * this
  · ring

/-- The state is the sum of two orthogonal eigenvectors of the rotation, with the eigenvalues `exp(±2iθ)`. -/
theorem exists_eigen (χ : A → Bool) (hs : nsq s = 1) : ∃ P R : A → ℂ, s = P + R ∧ braket P R = 0 ∧
    (-(mirror s * signs χ)) *ᵥ P = Complex.exp (2 * angle χ s * .I) • P ∧
    (-(mirror s * signs χ)) *ᵥ R = Complex.exp (-(2 * angle χ s * .I)) • R := by
  have on_good := rotate_plane (χ := χ) hs 1 (π / 2)
  have on_bad := rotate_plane (χ := χ) hs 1 0
  have sum := plane_angle (χ := χ) hs
  have unit_good := nsq_good (χ := χ) hs
  have unit_bad := nsq_bad (χ := χ) hs
  have orth : braket (good χ s) (bad χ s) = 0 ∧ braket (bad χ s) (good χ s) = 0 := by
    constructor <;> exact Finset.sum_eq_zero fun a _ => by cases h : χ a <;> simp [good, bad, sift, h]
  rw [add_comm (π / 2), sin_add_pi_div_two, cos_add_pi_div_two] at on_good
  rw [← neg_mul (2 * _ : ℂ), Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  simp only [plane, one_mul, zero_add, sin_pi_div_two, cos_pi_div_two, sin_zero, cos_zero, Complex.ofReal_one,
    Complex.ofReal_zero, one_smul, zero_smul, add_zero] at on_good on_bad sum
  generalize -(mirror s * signs χ) = Q at *
  generalize good χ s = g at *
  generalize bad χ s = b at *
  generalize angle χ s = θ at *
  subst sum
  push_cast at on_good on_bad
  by_cases h : sin θ = 0 ∨ cos θ = 0
  · have : Complex.sin (2 * θ) = 0 := by
      rcases h with h | h <;> simp [Complex.sin_two_mul, ← Complex.ofReal_sin, ← Complex.ofReal_cos, h]
    refine ⟨_, 0, (add_zero _).symm, by simp [braket], ?_, by simp⟩
    simp only [mulVec_add, mulVec_smul, on_good, on_bad, this]
    module
  rw [not_or] at h
  have I_sq := Complex.I_sq
  refine ⟨(-.I * (cos θ + sin θ * .I) / 2 : ℂ) • (g + Complex.I • b),
    (.I * (cos θ - sin θ * .I) / 2 : ℂ) • (g - Complex.I • b), ?_, ?_, ?_, ?_⟩
  · match_scalars <;> grind
  · rw [braket_smul_left, braket_smul_right, braket_sub_right, braket_smul_right]
    simp [braket_smul_left, braket_add_left, braket_self, unit_good h.1, unit_bad h.2, orth]
  all_goals
    simp only [mulVec_smul, mulVec_add, mulVec_sub, on_good, on_bad]
    match_scalars <;> grind

end Plane

end QL.Ket
