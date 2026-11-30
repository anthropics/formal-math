/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Matrix.Frobenius
public import QL.LinAlg.Positive.Factor
import QL.LinAlg.Matrix.Select

/-! # The operator norm `‖A‖` of a real matrix -/

public section

namespace Matrix

open QL WithLp
open scoped Norms.L2Operator MatrixOrder

variable {ι κ μ : Type*} {c : ℝ} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ]

variable (A : Matrix ι κ ℝ)

theorem norm_lin_le (x : EuclideanSpace ℝ κ) : ‖lin A x‖ ≤ ‖A‖ * ‖x‖ := l2_opNorm_mulVec A x

theorem l2_opNorm_le_iff {A : Matrix ι κ ℝ} (hc : 0 ≤ c) : ‖A‖ ≤ c ↔ ∀ x, ‖lin A x‖ ≤ c * ‖x‖ :=
  ContinuousLinearMap.opNorm_le_iff hc

@[simp] theorem l2_opNorm_transpose [DecidableEq ι] : ‖Aᵀ‖ = ‖A‖ := l2_opNorm_conjTranspose A

theorem l2_opNorm_transpose_mul : ‖Aᵀ * A‖ = ‖A‖ ^ 2 := (l2_opNorm_conjTranspose_mul_self A).trans (sq _).symm

theorem l2_opNorm_mul_transpose [DecidableEq ι] : ‖A * Aᵀ‖ = ‖A‖ ^ 2 := by simpa using l2_opNorm_transpose_mul Aᵀ

theorem l2_opNorm_one_le : ‖(1 : Matrix κ κ ℝ)‖ ≤ 1 := (l2_opNorm_le_iff zero_le_one).2 fun x => by simp

theorem l2_opNorm_orth_le {O : Matrix ι κ ℝ} (hO : Oᵀ * O = 1) : ‖O‖ ≤ 1 :=
  (l2_opNorm_le_iff zero_le_one).2 fun x => by rw [norm_lin_of_orth hO, one_mul]

theorem l2_opNorm_diagonal_le {d : κ → ℝ} (hc : 0 ≤ c) : ‖diagonal d‖ ≤ c ↔ ∀ i, |d i| ≤ c := by
  rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hc]; rfl

theorem norm_col_le (j : κ) : ‖toLp 2 (A.col j)‖ ≤ ‖A‖ := by
  simpa [lin_single] using norm_lin_le A (EuclideanSpace.single j 1)

theorem abs_le_l2_opNorm (i j) : |A i j| ≤ ‖A‖ := (PiLp.norm_apply_le (toLp 2 (A.col j)) i).trans (norm_col_le A j)

theorem norm₂_mulVec_le (x : κ → ℝ) : norm₂ (A *ᵥ x) ≤ ‖A‖ * norm₂ x := norm_lin_le A (toLp 2 x)

theorem l2_opNorm_le_iff_norm₂ {A : Matrix ι κ ℝ} (hc : 0 ≤ c) : ‖A‖ ≤ c ↔ ∀ x, norm₂ (A *ᵥ x) ≤ c * norm₂ x :=
  (l2_opNorm_le_iff hc).trans (WithLp.equiv 2 _).forall_congr_left

theorem abs_dot_mulVec_le (x : ι → ℝ) (y : κ → ℝ) : |x ⬝ᵥ A *ᵥ y| ≤ ‖A‖ * (norm₂ x * norm₂ y) := by
  grw [abs_dot_le, norm₂_mulVec_le, mul_left_comm]

theorem abs_quad_le (A : Matrix κ κ ℝ) (v : κ → ℝ) : |quad A v| ≤ ‖A‖ * (v ⬝ᵥ v) := by
  rw [← norm₂_sq, sq]
  exact abs_dot_mulVec_le A v v

theorem IsSymm.le_norm_smul {A : Matrix κ κ ℝ} (h : A.IsSymm) : A ≤ ‖A‖ • 1 :=
  le_of_quad h (isSymm_one.smul _) fun x => by
    simpa [quad_one] using le_of_abs_le (abs_quad_le A x)

theorem l2_opNorm_le_frob : ‖A‖ ≤ frob A := (l2_opNorm_le_iff (norm_nonneg _)).2 fun x => by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, frob_sq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq ..

theorem norm_lin_le_frob (x : EuclideanSpace ℝ κ) : ‖lin A x‖ ≤ frob A * ‖x‖ := by
  grw [norm_lin_le, l2_opNorm_le_frob]

theorem frob_sq_le : frob A ^ 2 ≤ Fintype.card κ * ‖A‖ ^ 2 := by
  rw [frob_sq_eq_col, ← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun j _ => pow_le_pow_left₀ (norm_nonneg _) (norm_col_le A j) 2

theorem frob_le_sqrt_mul : frob A ≤ √(Fintype.card κ) * ‖A‖ :=
  le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by positivity)]; exact frob_sq_le A) (by positivity)

theorem frob_mul_le (B : Matrix κ μ ℝ) : frob (A * B) ≤ ‖A‖ * frob B := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [mul_pow, frob_sq_eq_col, frob_sq_eq_col, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ =>
    mul_pow ‖A‖ _ 2 ▸ pow_le_pow_left₀ (norm_nonneg _) (norm_lin_le A (toLp 2 (B.col j))) 2

theorem frob_mul_le' [DecidableEq μ] (B : Matrix κ μ ℝ) : frob (A * B) ≤ frob A * ‖B‖ := by
  simpa [← transpose_mul, mul_comm] using frob_mul_le Bᵀ Aᵀ

/-- The error in `V G Vᵀ` that an error in `V` causes. -/
theorem frob_conj_sub [DecidableEq ι] (V W : Matrix ι κ ℝ) (G : Matrix κ κ ℝ) :
    frob (V * G * Vᵀ - W * G * Wᵀ) ≤ frob (V - W) * ‖G‖ * (‖V‖ + ‖W‖) := by
  have telescope : V * G * Vᵀ - W * G * Wᵀ = (V - W) * G * Vᵀ + W * (G * (V - W)ᵀ) := by
    simp only [Matrix.sub_mul, transpose_sub, Matrix.mul_sub, Matrix.mul_assoc]; abel
  grw [telescope, frob_add_le, frob_mul_le' _ Vᵀ, frob_mul_le' _ G, frob_mul_le W, frob_mul_le G, l2_opNorm_transpose,
    frob_transpose]
  exact le_of_eq (by ring)

theorem transpose_mul_le_iff {A : Matrix ι κ ℝ} (hc : 0 ≤ c) : Aᵀ * A ≤ c ^ 2 • 1 ↔ ‖A‖ ≤ c := by
  rw [le_iff_quad (posSemidef_transpose_mul A).isSymm (isSymm_one.smul _), l2_opNorm_le_iff_norm₂ hc]
  refine forall_congr' fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm₂_mulVec_sq, mul_pow, norm₂_sq]
  simp [quad_one]

theorem mul_transpose_le [DecidableEq ι] : A * Aᵀ ≤ ‖A‖ ^ 2 • 1 :=
  (transpose_mul_le_iff (A := Aᵀ) (norm_nonneg A)).2 (l2_opNorm_transpose A).le

theorem l2_opNorm_orth_mul_mul [DecidableEq μ] {O : Matrix ι κ ℝ} {P : Matrix μ κ ℝ} (hO : Oᵀ * O = 1) (hP : Pᵀ * P = 1)
    (D : Matrix κ κ ℝ) : ‖O * D * Pᵀ‖ = ‖D‖ := by
  classical
  refine le_antisymm ?_ ((congrArg _ (orth_mul_mul_cancel hO D hP)).ge.trans ?_) <;>
    grw [l2_opNorm_mul, l2_opNorm_mul, l2_opNorm_transpose, l2_opNorm_orth_le hO, l2_opNorm_orth_le hP, one_mul,
      mul_one]

end Matrix
