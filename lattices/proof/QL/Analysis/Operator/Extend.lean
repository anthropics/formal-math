/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Operator.Compress
public import QL.Analysis.Operator.DetTrace

/-! # Operators on a subspace, extended by zero; the trace of a positive semidefinite operator -/

public section

namespace QL.Operator

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {U : Submodule ℝ V}
  {A : Op V}

/-! ## Extension by zero -/

theorem extend_eq (U : Submodule ℝ V) (Z : Op U) : extend U Z = U.subtypeL ∘L Z ∘L U.orthogonalProjectionOnto := by
  rw [conj_apply, Submodule.adjoint_orthogonalProjectionOnto]

@[simp] theorem compress_extend (Z : Op U) : compress U (extend U Z) = Z := by
  ext x
  simp [compress_eq, extend_eq]

theorem tr_extend (Z : Op U) : tr (extend U Z) = tr Z := by
  have absorbed : U.starProjection * extend U Z = extend U Z := by
    ext x
    simp [extend_eq]
  rw [← absorbed, ← tr_compress, compress_extend]

theorem extend_nonneg {Z : Op U} (h : 0 ≤ Z) : 0 ≤ extend U Z := conj_nonneg _ h

theorem extend_ne_zero {Z : Op U} (h : Z ≠ 0) : extend U Z ≠ 0 := fun zero =>
  h (by rw [← compress_extend Z, zero, map_zero])

/-- A positive semidefinite operator is positive definite on the orthogonal complement of its kernel, which is its
image, and zero on the kernel. -/
theorem exists_eq_extend (h : 0 ≤ A) :
    ∃ (U : Submodule ℝ V) (Z : Op U), IsPositiveDefinite Z ∧ A = extend U Z := by
  have symm := symm_of_nonneg h
  have nonneg : 0 ≤ compress A.kerᗮ A := conj_nonneg _ h
  refine ⟨A.kerᗮ, compress _ A, .of_qf (symm_of_nonneg nonneg) fun x hx => ?_, ?_⟩
  · refine (qf_nonneg nonneg x).lt_of_ne' fun zero => hx ?_
    have in_ker : (x : V) ∈ A.ker := apply_eq_zero_of_qf h ((qf_conj A.kerᗮ.subtypeL A x).symm.trans zero)
    exact Subtype.ext (inner_self_eq_zero.1 (x.2 x in_ker))
  · refine ext_qf symm (symm_of_nonneg (extend_nonneg nonneg)) fun x => ?_
    have in_ker : A (A.ker.starProjection x) = 0 := A.ker.starProjection_apply_mem x
    calc qf A x = qf A (A.kerᗮ.starProjection x + A.ker.starProjection x) := by
          rw [add_comm, Submodule.starProjection_add_starProjection_orthogonal]
      _ = qf A (A.kerᗮ.starProjection x) := by
          rw [qf_add_right symm, qf_eq A (A.ker.starProjection x), in_ker]
          simp
      _ = _ := by
          rw [qf_conj, qf_conj]
          rfl

/-! ## The trace -/

/-- Each eigenvalue is at most the sum of all. -/
theorem le_tr_smul_one (h : 0 ≤ A) : A ≤ tr A • (1 : Op V) := by
  have symm := symm_of_nonneg h
  have eigen := isEigenbasis_eig symm
  refine eigen.le_smul_one_iff.2 fun i => ?_
  calc eig A i = qf A (symm.eigenvectorBasis rfl i) := by
        rw [qf_eq, eigen i, inner_smul_right, real_inner_self_eq_norm_sq, OrthonormalBasis.norm_eq_one]
        simp
    _ ≤ tr A := by
        rw [tr_eq_sum_qf (symm.eigenvectorBasis rfl)]
        exact Finset.single_le_sum (fun j _ => qf_nonneg h _) (Finset.mem_univ i)

theorem tr_pos (h : 0 ≤ A) (h0 : A ≠ 0) : 0 < tr A :=
  (tr_nonneg h).lt_of_ne' fun zero => h0 (le_antisymm (by simpa [zero] using le_tr_smul_one h) h)

end QL.Operator
