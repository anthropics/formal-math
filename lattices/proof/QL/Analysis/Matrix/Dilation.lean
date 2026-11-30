/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Positive.Factor
import QL.Analysis.Matrix.OpNorm
import QL.Analysis.Matrix.Trace
public import QLStatement.Base.Math.Blocks

/-! # The symmetric dilation of a real matrix -/

public section

namespace Matrix

open QL Finset
open scoped Matrix.Norms.L2Operator MatrixOrder

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype σ]

theorem dilation_sq (B : Matrix ι κ ℝ) : dilation B * dilation B = fromBlocks (B * Bᵀ) 0 0 (Bᵀ * B) := by
  simp [dilation, fromBlocks_multiply]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem dilation_sum (g : σ → ℝ) (B : σ → Matrix ι κ ℝ) : ∑ k, g k • dilation (B k) = dilation (∑ k, g k • B k) := by
  ext (i | i) (j | j) <;> simp [dilation, Matrix.sum_apply]

theorem norm_pow_le_dilation (B : Matrix ι κ ℝ) {p : ℕ} (hp : p ≠ 0) :
    2 * ‖B‖ ^ (2 * p) ≤ (dilation B ^ (2 * p)).trace := by
  have cols := norm_pow_le_trace Bᵀ hp
  rw [l2_opNorm_transpose, transpose_transpose] at cols
  rw [pow_mul (dilation B), sq, dilation_sq, fromBlocks_diagonal_pow, trace, Fintype.sum_sum_type, two_mul (‖B‖ ^ _)]
  exact add_le_add (norm_pow_le_trace B hp) cols

theorem sum_dilation_sq_le (B : σ → Matrix ι κ ℝ) :
    ∑ k, dilation (B k) * dilation (B k) ≤ max ‖∑ k, B k * (B k)ᵀ‖ ‖∑ k, (B k)ᵀ * B k‖ • 1 := by
  have blocks : ∑ k, dilation (B k) * dilation (B k) = fromBlocks (∑ k, B k * (B k)ᵀ) 0 0 (∑ k, (B k)ᵀ * B k) := by
    ext (i | i) (j | j) <;> simp [dilation_sq, Matrix.sum_apply]
  have rows := (posSemidef_sum univ fun k _ => posSemidef_mul_transpose (B k)).isSymm.le_norm_smul
  have cols := (posSemidef_sum univ fun k _ => posSemidef_transpose_mul (B k)).isSymm.le_norm_smul
  rw [blocks, ← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
  exact fromBlocks_mono (rows.trans (smul_le_smul_of_nonneg_right (le_max_left ..) zero_le_one))
    (cols.trans (smul_le_smul_of_nonneg_right (le_max_right ..) zero_le_one))

end Matrix
