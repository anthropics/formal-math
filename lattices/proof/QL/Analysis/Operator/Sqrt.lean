/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Operator.Definite
import QL.Analysis.Operator.Spectral

/-! # Square roots of positive semidefinite operators; conjugation by a square root -/

public section

namespace QL.Operator

open InnerProductSpace Euclid

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {A B S X : Op V}

theorem sqrt_symm (X : Op V) : (CFC.sqrt X).IsSymmetric := symm_of_nonneg (CFC.sqrt_nonneg X)

protected theorem IsPositiveDefinite.sqrt (h : IsPositiveDefinite X) : IsPositiveDefinite (CFC.sqrt X) :=
  pos_of_isUnit (CFC.sqrt_nonneg X) ((CFC.isUnit_sqrt_iff X h.nonneg).2 h.isUnit)

/-- `X^{1/2}` carries the form `X` to the inner product. -/
theorem inner_sqrt (h : 0 ≤ X) (x y : V) : ⟪CFC.sqrt X x, CFC.sqrt X y⟫_ℝ = ⟪x, X y⟫_ℝ :=
  (sqrt_symm X ..).trans (congrArg _ congr($(CFC.sqrt_mul_sqrt_self X h) y))

theorem qf_eq_norm_sqrt (h : 0 ≤ X) (x : V) : qf X x = ‖CFC.sqrt X x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_sqrt h, qf_eq]

/-! ## Conjugation by a square root -/

/-- `A ↦ S^{1/2} A S^{1/2}` -/
noncomputable abbrev conjSqrt (S : Op V) : Op V →L[ℝ] Op V := conj (CFC.sqrt S)

theorem conjSqrt_apply (S A : Op V) : conjSqrt S A = CFC.sqrt S * A * CFC.sqrt S := conj_of_symm (sqrt_symm S) A

theorem conjSqrt_one (hS : 0 ≤ S) : conjSqrt S 1 = S := by
  rw [conjSqrt_apply, mul_one, CFC.sqrt_mul_sqrt_self S hS]

namespace IsPositiveDefinite

variable (hS : IsPositiveDefinite S)
include hS

theorem conjSqrt_conjSqrt_inv (X : Op V) : conjSqrt S (conjSqrt (inv S) X) = X := by
  rw [← conj_comp, CFC.sqrt_ringInverse, ← ContinuousLinearMap.mul_def, hS.sqrt.inv_mul, conj_one]

theorem conjSqrt_inv : conjSqrt S (inv S) = 1 := by
  simpa only [conjSqrt_one hS.inv.nonneg] using hS.conjSqrt_conjSqrt_inv 1

end IsPositiveDefinite

end QL.Operator
