/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Operator.Spectral
public import QL.Analysis.Operator.Sqrt
import Mathlib.Analysis.InnerProductSpace.Trace

/-! # Determinant and trace of operators -/

public section

namespace QL.Operator

open Module Real InnerProductSpace Euclid

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A B X Y : Op V}

/-! ## The determinant -/

theorem det_mul (A B : Op V) : (A * B).det = A.det * B.det := LinearMap.det.map_mul (A : V →ₗ[ℝ] V) B

theorem det_one : (1 : Op V).det = 1 := LinearMap.det.map_one

theorem det_smul (c : ℝ) (A : Op V) : (c • A).det = c ^ finrank ℝ V * A.det := LinearMap.det_smul c (A : V →ₗ[ℝ] V)

variable [FiniteDimensional ℝ V]

@[sign] theorem IsPositiveDefinite.det_pos (h : IsPositiveDefinite X) : 0 < X.det :=
  det_matOf onb X ▸ ((posDef_matOf onb).2 h).det_pos

theorem IsPositiveDefinite.sqrt_det_pos (h : IsPositiveDefinite X) : 0 < √X.det := sqrt_pos.2 h.det_pos

theorem det_nonneg (h : 0 ≤ X) : 0 ≤ X.det := det_matOf onb X ▸ ((posSemidef_matOf onb).2 h).det_nonneg

theorem det_sqrt (h : 0 ≤ X) : (CFC.sqrt X).det = √X.det := by
  rw [← sqrt_mul_self (det_nonneg (CFC.sqrt_nonneg X)), ← det_mul, CFC.sqrt_mul_sqrt_self X h]

/-! ## The trace -/

theorem tr_mul_comm (A B : Op V) : tr (A * B) = tr (B * A) := LinearMap.trace_mul_comm ℝ (A : V →ₗ[ℝ] V) B

theorem tr_rankOne_mul (w : V) (A : Op V) : tr (rankOne ℝ w w * A) = qf A w := by
  rw [tr_mul_comm, tr_eq, ContinuousLinearMap.mul_def, comp_rankOne, trace_rankOne, qf_eq]

theorem tr_eq_sum_qf {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) (A : Op V) : tr A = ∑ i, qf A (b i) :=
  LinearMap.trace_eq_sum_inner _ b

theorem tr_mono (h : A ≤ B) : tr A ≤ tr B := by
  rw [tr_eq_sum_qf onb, tr_eq_sum_qf onb]
  exact Finset.sum_le_sum fun i _ => qf_mono h _

theorem tr_nonneg (h : 0 ≤ A) : 0 ≤ tr A := (map_zero tr).symm.trans_le (tr_mono h)

/-! ## The trace norm -/

theorem _root_.QL.abs_inner_le_traceNorm {T : V →ₗ[ℝ] V} (h : T.IsSymmetric) (p q : V) :
    |⟪p, T q⟫_ℝ| ≤ traceNorm h * (‖p‖ * ‖q‖) := by
  set u := h.eigenvectorBasis rfl
  have coord_le (x : V) (i) : |⟪u i, x⟫_ℝ| ≤ ‖x‖ := by simpa using abs_real_inner_le_norm (u i) x
  rw [← u.sum_inner_mul_inner p (T q), traceNorm, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← h, h.apply_eigenvectorBasis, real_inner_smul_left, abs_mul, abs_mul, mul_left_comm, real_inner_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (coord_le p i) (coord_le q i) (abs_nonneg _) (norm_nonneg _))
    (abs_nonneg _)

end QL.Operator
