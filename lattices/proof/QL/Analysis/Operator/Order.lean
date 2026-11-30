/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Analysis.Operator.Form
import QL.Analysis.Operator.Dictionary

/-! # The Loewner order: forms, norms, conjugation -/

public section

namespace QL.Operator

open Module Set Filter Topology InnerProductSpace Euclid

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {A B : Op V} {x : V} {c : ℝ}

theorem le_iff : A ≤ B ↔ (B - A).IsSymmetric ∧ ∀ x, qf A x ≤ qf B x := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_iff]
  refine and_congr_right fun _ => forall_congr' fun x => ?_
  rw [real_inner_comm, ← sub_nonneg (a := qf B x), ← qf_sub, qf_eq]

theorem le_iff_of_symm (hA : A.IsSymmetric) (hB : B.IsSymmetric) : A ≤ B ↔ ∀ x, qf A x ≤ qf B x :=
  le_iff.trans (and_iff_right (hB.sub hA))

theorem qf_mono (h : A ≤ B) (x : V) : qf A x ≤ qf B x := (le_iff.1 h).2 x

theorem qf_nonneg (h : 0 ≤ A) (x : V) : 0 ≤ qf A x := (qf_zero x).symm.trans_le (qf_mono h x)

theorem symm_of_le (hA : A.IsSymmetric) (h : A ≤ B) : B.IsSymmetric := by
  have sum_symm : ((B - A) + A).IsSymmetric := (le_iff.1 h).1.add hA
  rwa [sub_add_cancel] at sum_symm

theorem symm_of_nonneg (h : 0 ≤ A) : A.IsSymmetric := symm_of_le .zero h

theorem nonneg_of_qf (hA : A.IsSymmetric) (h : ∀ x, 0 ≤ qf A x) : 0 ≤ A :=
  (le_iff_of_symm .zero hA).2 fun x => (qf_zero x).trans_le (h x)

theorem rankOne_nonneg (x : V) : 0 ≤ rankOne ℝ x x :=
  ContinuousLinearMap.nonneg_iff_isPositive.2 (isPositive_rankOne_self x)

/-- If `0 ⪯ A` and `xᵀAx = 0`, then `Ax = 0`. -/
theorem apply_eq_zero_of_qf (h0 : 0 ≤ A) (h : qf A x = 0) : A x = 0 := by
  have schwarz : ⟪A x, A x⟫_ℝ ^ 2 ≤ qf A (A x) * qf A x :=
    (form A).apply_sq_le_of_symm (qf_nonneg h0) ⟨(isSymm_form.2 (symm_of_nonneg h0)).eq⟩ (A x) x
  simpa [h] using schwarz

instance : OrderClosedTopology (Op V) := by
  refine ⟨?_⟩
  simp only [le_iff, ofPred_and, ofPred_forall]
  exact (isClosed_symm.preimage (f := fun p : Op V × Op V => p.2 - p.1) (by fun_prop)).inter
    (isClosed_iInter fun x => isClosed_le (by fun_prop) (by fun_prop))

/-! ## Norms -/

theorem le_norm_smul_one (hA : A.IsSymmetric) : A ≤ ‖A‖ • (1 : Op V) :=
  (le_iff_of_symm hA (smul_one_symm _)).2 fun x => by simpa using (le_abs_self _).trans (abs_qf_le A x)

theorem norm_le_of_le [FiniteDimensional ℝ V] (h0 : 0 ≤ A) (hc : 0 ≤ c) (h : A ≤ c • (1 : Op V)) : ‖A‖ ≤ c :=
  norm_matOf onb A ▸ (((posSemidef_matOf onb).2 h0).norm_le_iff hc).2 (by simpa using (matOf_le_iff onb).2 h)

theorem norm_mono [FiniteDimensional ℝ V] (h0 : 0 ≤ A) (h : A ≤ B) : ‖A‖ ≤ ‖B‖ :=
  norm_le_of_le h0 (norm_nonneg _) (h.trans (le_norm_smul_one (symm_of_nonneg (h0.trans h))))

variable [FiniteDimensional ℝ V]

/-! ## Conjugation -/

section Conj

variable {V' : Type} [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']

theorem conj_mono (P : V' →L[ℝ] V) (h : A ≤ B) : conj P A ≤ conj P B :=
  sub_nonneg.1 (map_sub (conj P) B A ▸ ContinuousLinearMap.nonneg_iff_isPositive.2
    (ContinuousLinearMap.IsPositive.adjoint_conj h P))

theorem conj_nonneg (P : V' →L[ℝ] V) (h : 0 ≤ A) : 0 ≤ conj P A := (map_zero _).ge.trans (conj_mono P h)

end Conj

/-! ## Limits -/

instance : CompactIccSpace (Op V) := .mk fun {A B} => by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_Icc
    ((Metric.isBounded_closedBall (x := A) (r := ‖B - A‖)).subset fun X hX => ?_)
  rw [mem_closedBall_iff_norm]
  exact norm_mono (sub_nonneg.2 hX.1) (sub_le_sub_right hX.2 _)

end QL.Operator
