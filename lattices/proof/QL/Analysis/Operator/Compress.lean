/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Operator.Spectral
import QL.LinAlg.Positive.Interlacing
import QL.Analysis.Operator.DetTrace
public import PaperDetails.Common.Orthogonal

/-! # Compression of an operator to a subspace -/

public section

namespace QL.Operator

open Module Real Set Filter Topology InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A X : Op V}
  {U : Submodule ℝ V}

theorem compress_eq (U : Submodule ℝ V) (X : Op V) : compress U X = U.orthogonalProjectionOnto ∘L X ∘L U.subtypeL := by
  rw [conj_apply, Submodule.adjoint_subtypeL]

@[simp] theorem compress_one : compress U (1 : Op V) = 1 := by
  ext x
  simp [compress_eq]

theorem tr_compress (U : Submodule ℝ V) (X : Op V) : tr (compress U X) = tr (U.starProjection * X) := by
  rw [tr_mul_comm, compress_eq]
  exact LinearMap.trace_comp_comm' ((X ∘L U.subtypeL : U →L[ℝ] V) : U →ₗ[ℝ] V)
    (U.orthogonalProjectionOnto : V →ₗ[ℝ] U)

theorem tr_compress_le (h : 0 ≤ X) (U : Submodule ℝ V) : tr (compress U X) ≤ tr X := by
  have complement : 0 ≤ tr (compress Uᗮ X) := tr_nonneg (conj_nonneg _ h)
  rw [tr_compress, Submodule.starProjection_orthogonal, sub_mul, map_sub, ← tr_compress] at complement
  exact sub_nonneg.1 complement

open Euclid in
/-- The trace and the norm of `X` bound those of its compression to the span of an independent family. -/
theorem gramOp_le {ι : Type} [Fintype ι] [DecidableEq ι] {u : ι → V} (hu : LinearIndependent ℝ u) (hA : 0 ≤ A) :
    ((Matrix.gram ℝ u)⁻¹ * gramOp u A).trace ≤ tr A ∧ (‖A‖ • Matrix.gram ℝ u - gramOp u A).PosSemidef := by
  have pull (X) : gramOp u X = gramOp (Basis.span hu) (compress _ X) := by
    ext
    simp [gramOp_apply, compress_eq]
  have one : Matrix.gram ℝ u = gramOp u 1 := rfl
  constructor
  · rw [one, pull, pull, compress_one, trace_inv_mul_gramOp]
    exact tr_compress_le hA _
  · rw [one, ← map_smul, ← map_sub]
    exact posSemidef_gramOp (sub_nonneg.2 (le_norm_smul_one (symm_of_nonneg hA))) u

end QL.Operator
