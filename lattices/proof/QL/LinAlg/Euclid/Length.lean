/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Form.Matrix
public import QL.LinAlg.Matrix.Dot
import QL.LinAlg.Euclid.Norm
import QL.LinAlg.Matrix.Conj
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperDetails.Common.RealMatrix

/-! # The Euclidean length `norm₂` of a real vector -/

public section

namespace QL

open Matrix WithLp EuclideanSpace

variable {ι κ : Type*} {c : ℝ} [Fintype ι] [Fintype κ]

variable (x y : ι → ℝ)

theorem norm₂_sq : norm₂ x ^ 2 = x ⬝ᵥ x := norm_sq_eq_dot (toLp 2 x)

theorem norm₂_eq_sqrt_dot : norm₂ x = √(x ⬝ᵥ x) := by rw [← norm₂_sq, Real.sqrt_sq (norm_nonneg _)]

/-! The laws of a norm, with `norm₂` on both sides. -/

theorem norm₂_smul (a : ℝ) (x : ι → ℝ) : norm₂ (a • x) = |a| * norm₂ x := norm_smul a (toLp 2 x)

theorem norm₂_add_le : norm₂ (x + y) ≤ norm₂ x + norm₂ y := norm_add_le (toLp 2 x) (toLp 2 y)

theorem abs_le_norm₂ (i : ι) : |x i| ≤ norm₂ x := PiLp.norm_apply_le (toLp 2 x) i

/-- Cauchy-Schwarz for the dot product. -/
theorem abs_dot_le : |x ⬝ᵥ y| ≤ norm₂ x * norm₂ y :=
  inner_eq_dot (toLp 2 x) (toLp 2 y) ▸ abs_real_inner_le_norm (toLp 2 x) (toLp 2 y)

variable {x y}

theorem norm₂_pos (h : x ≠ 0) : 0 < norm₂ x := norm_pos_iff.2 (by simpa)

theorem norm₂_eq_one : norm₂ x = 1 ↔ x ⬝ᵥ x = 1 := by rw [norm₂_eq_sqrt_dot, Real.sqrt_eq_one]

theorem norm₂_le_of_sq (hc : 0 ≤ c) (h : x ⬝ᵥ x ≤ c ^ 2) : norm₂ x ≤ c := le_of_sq_le_sq ((norm₂_sq x).trans_le h) hc

theorem dot_self_inv_norm₂_smul (h : 0 < norm₂ x) : ((norm₂ x)⁻¹ • x) ⬝ᵥ ((norm₂ x)⁻¹ • x) = 1 := by
  rw [← norm₂_eq_one, norm₂_smul, abs_of_pos (inv_pos.2 h), inv_mul_cancel₀ h.ne']

theorem norm₂_mulVec_sq (A : Matrix κ ι ℝ) (x : ι → ℝ) : norm₂ (A *ᵥ x) ^ 2 = quad (Aᵀ * A) x := by
  rw [norm₂_sq, quad_transpose_mul]

end QL
