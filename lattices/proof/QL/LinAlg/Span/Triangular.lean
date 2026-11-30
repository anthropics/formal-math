/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Span.Comb
public import Mathlib.LinearAlgebra.Matrix.Block
import QL.LinAlg.Span.Basic

/-! # Ordered families: triangular changes keep the spans of the initial segments; the last coefficient -/

public section

open Submodule

variable {R M ι : Type*} [LinearOrder ι] [AddCommGroup M] {b c : ι → M} {S : Set ι} {i : ι}

namespace Submodule

variable [Ring R] [Module R M] (h : ∀ i ∈ S, b i - c i ∈ span R (b '' Set.Iio i)) (hS : IsLowerSet S)
include h hS

theorem mem_span_image_of_sub_mem (hi : i ∈ S) : c i ∈ span R (b '' S) := by
  simpa using sub_mem (subset_span (Set.mem_image_of_mem b hi))
    (span_mono (Set.image_mono fun _ lt => hS (le_of_lt lt) hi) (h i hi))

theorem span_image_eq_of_sub_mem [WellFoundedLT ι] : span R (c '' S) = span R (b '' S) := by
  refine span_eq_span (Set.image_subset_iff.2 fun _ => mem_span_image_of_sub_mem h hS)
    (Set.image_subset_iff.2 fun i hi => ?_)
  induction i using WellFoundedLT.induction with | ind i ih => ?_
  have earlier : b i - c i ∈ span R (c '' S) :=
    span_le.2 (Set.image_subset_iff.2 fun j lt => ih j lt (hS (le_of_lt lt) hi)) (h i hi)
  simpa using add_mem earlier (subset_span (Set.mem_image_of_mem c hi))

omit h hS in
theorem span_range_eq_of_sub_mem [WellFoundedLT ι] (h : ∀ i, b i - c i ∈ span R (b '' Set.Iio i)) :
    span R (Set.range c) = span R (Set.range b) := by
  simpa using span_image_eq_of_sub_mem (fun i _ => h i) isLowerSet_univ

/-! ## The last coefficient -/

omit h hS

/-- A combination differs from its last term by a combination of the earlier members. -/
theorem sum_sub_last_mem {t : Finset ι} {z : ι → R} (hi : i ∈ t) (last : ∀ j ∈ t, i < j → z j = 0) :
    ∑ j ∈ t, z j • b j - z i • b i ∈ span R (b '' Set.Iio i) := by
  rw [← Finset.add_sum_erase _ _ hi, add_sub_cancel_left]
  refine sum_mem fun j hj => (Finset.ne_of_mem_erase hj).lt_or_gt.elim
    (fun lt => smul_mem _ _ (subset_span ⟨j, lt, rfl⟩)) fun lt => ?_
  simp [last j (Finset.mem_of_mem_erase hj) lt]

private theorem sub_last_mem {z : ι →₀ R} (ne : z ≠ 0) :
    ∃ j ∈ z.support, Finsupp.linearCombination R b z - z j • b j ∈ span R (b '' Set.Iio j) :=
  have ⟨j, hj, last⟩ := z.support.exists_max_image id (Finsupp.support_nonempty_iff.2 ne)
  ⟨j, hj, sum_sub_last_mem hj fun l hl lt => absurd (last l hl) lt.not_ge⟩

/-- A nonzero vector of the span has a last nonzero coefficient. -/
theorem exists_last_coeff {x : M} (hx : x ∈ span R (b '' S)) (ne : x ≠ 0) :
    ∃ j ∈ S, ∃ z : R, z ≠ 0 ∧ x - z • b j ∈ span R (b '' Set.Iio j) := by
  obtain ⟨z, supp, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 hx
  obtain ⟨j, hj, mem⟩ := sub_last_mem (b := b) (z := z) fun zero => ne (by simp [zero])
  exact ⟨j, supp hj, z j, Finsupp.mem_support_iff.1 hj, mem⟩

end Submodule

theorem Matrix.IsLowerTriangular.span_comb [Field R] [Module R M] [Fintype ι] {T : Matrix ι ι R}
    (lower : T.IsLowerTriangular) (diag : ∀ i, T i i ≠ 0) (b : ι → M) (hS : IsLowerSet S) :
    span R (T.comb b '' S) = span R (b '' S) := by
  have scaled (S) : span R ((fun i => T i i • b i) '' S) = span R (b '' S) :=
    span_image_smul (fun i _ => diag i) fun _ _ => rfl
  refine (span_image_eq_of_sub_mem (fun i _ => ?_) hS).trans (scaled S)
  rw [scaled, ← neg_mem_iff, neg_sub]
  exact sum_sub_last_mem (Finset.mem_univ i) fun _ _ lt => lower lt
