/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Euclid.Gram
public import QL.LinAlg.Form.Stretch
import Mathlib.LinearAlgebra.Transvection.Basic

/-! # The map that stretches one direction of a Euclidean space

It is the dilation of P02 Lemma 4.2 (factor `2`); for the factor `√(1 + μ)` it represents the form `stretched`. -/

public section

namespace QL.Euclid

open Matrix Module Submodule
open LinearMap.BilinForm (stretched stretched_apply le_stretched stretched_le gramOn_stretched)
open scoped InnerProductSpace

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The map `Id + (a - 1) x xᵀ / ‖x‖²`: it multiplies `x` by `a` and fixes the vectors orthogonal to `x`. -/
noncomputable def stretch (x : F) (a : ℝ) : F →ₗ[ℝ] F :=
  .transvection (innerₗ F x) (((a - 1) / ‖x‖ ^ 2) • x)

variable {x : F} {a μ : ℝ}

theorem stretch_apply (x : F) (a : ℝ) (y : F) : stretch x a y = y + ((a - 1) * (⟪x, y⟫_ℝ / ‖x‖ ^ 2)) • x := by
  simp [stretch, LinearMap.transvection.apply, smul_smul, mul_div_left_comm]

@[simp] theorem stretch_zero (a : ℝ) : stretch (0 : F) a = .id := LinearMap.ext (by simp [stretch_apply])

theorem inner_stretch_comm (x : F) (a : ℝ) (y z : F) : ⟪stretch x a y, z⟫_ℝ = ⟪y, stretch x a z⟫_ℝ := by
  simp only [stretch_apply, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm x y]
  ring

variable (hx : x ≠ 0)
include hx

/-- `x`, hence its norm, is multiplied by `a`. -/
theorem stretch_self (a : ℝ) : stretch x a x = a • x := by
  rw [stretch_apply, real_inner_self_eq_norm_sq, div_self (by positivity)]
  module

theorem stretch_stretch (a b : ℝ) (y : F) : stretch x a (stretch x b y) = stretch x (a * b) y := by
  simp only [stretch_apply, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, add_assoc, ← add_smul]
  congr 2
  field

theorem stretch_inv (ha : a ≠ 0) (y : F) :
    stretch x a (stretch x a⁻¹ y) = y ∧ stretch x a⁻¹ (stretch x a y) = y := by
  simp [stretch_stretch hx, ha, stretch_apply x 1]

theorem injective_stretch (ha : a ≠ 0) : Function.Injective (stretch x a) :=
  Function.LeftInverse.injective fun y => (stretch_inv hx ha y).2

theorem disjoint_ker_stretch (ha : a ≠ 0) (U : Submodule ℝ F) : Disjoint U (LinearMap.ker (stretch x a)) :=
  LinearMap.ker_eq_bot.2 (injective_stretch hx ha) ▸ disjoint_bot_right

/-- `⟨y, z⟩ + μ ⟨x, y⟩ ⟨x, z⟩ / |x|²`. P02, proof of Lemma 4.2: the map is symmetric, and its square is
`Id + μ x xᵀ / |x|²` (there `μ = 3`). -/
theorem inner_stretch (h : a ^ 2 = 1 + μ) (y z : F) :
    ⟪stretch x a y, stretch x a z⟫_ℝ = stretched (innerₗ F) x μ y z := by
  rw [inner_stretch_comm, stretch_stretch hx, stretch_apply, inner_add_right, real_inner_smul_right, ← sq, h,
    stretched_apply]
  simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq, real_inner_comm x y]
  ring

theorem norm_stretch_sq (h : a ^ 2 = 1 + μ) (y : F) :
    ‖stretch x a y‖ ^ 2 = ‖y‖ ^ 2 + μ * ⟪x, y⟫_ℝ ^ 2 / ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_stretch hx h, stretched_apply]
  simp only [innerₗ_apply_apply, real_inner_self_eq_norm_sq]
  ring

theorem norm_stretch_mem (ha : 1 ≤ a) (y : F) : ‖y‖ ≤ ‖stretch x a y‖ ∧ ‖stretch x a y‖ ≤ a * ‖y‖ := by
  have μ_nonneg : 0 ≤ a ^ 2 - 1 := sub_nonneg.2 (one_le_pow₀ ha)
  have norm_sq := (real_inner_self_eq_norm_sq _).symm.trans (inner_stretch hx (add_sub_cancel 1 (a ^ 2)).symm y y)
  refine ⟨le_of_sq_le_sq ?_ (norm_nonneg _), le_of_sq_le_sq ?_ (by positivity)⟩ <;> rw [norm_sq]
  · simpa using le_stretched isInner_innerₗ μ_nonneg y
  · simpa [mul_pow] using stretched_le isInner_innerₗ μ_nonneg y

/-- The Gram matrix `G` changes to `G + μ w wᵀ / |x|²`, where `w = (⟨x, b_i⟩)_i`. -/
theorem gram_stretch {κ : Type} (h : a ^ 2 = 1 + μ) (b : κ → F) : gram ℝ (fun i => stretch x a (b i)) =
    gram ℝ b + (μ / ‖x‖ ^ 2) • vecMulVec (dualCoords (innerₗ F) b x) (dualCoords (innerₗ F) b x) := by
  rw [← real_inner_self_eq_norm_sq]
  exact (Matrix.ext fun _ _ => inner_stretch hx h ..).trans (gramOn_stretched x μ isInner_innerₗ.symm b)

variable [FiniteDimensional ℝ F]

theorem det_stretch (a : ℝ) : (stretch x a).det = a := by
  simp [stretch, field]

end QL.Euclid
