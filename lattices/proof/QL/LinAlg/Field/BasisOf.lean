/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Field.Proj

/-! # The canonical basis of a subspace -/

public section

namespace QL

open Matrix Module Submodule

variable {K ι : Type} [Field K] [IsFormallyReal K] [Fintype ι] [DecidableEq ι] [Enumeration ι]

/-- The canonical basis of a subspace, as the rows of a matrix: the greedy choice among the rows of its projector. -/
@[expose] noncomputable def basisOf (W : Submodule K (ι → K)) : Matrix (Fin (finrank K W)) ι K := fun a =>
  projOf W (indepIdx K (projOf W).row (a.cast (by rw [span_projOf])))

variable (W : Submodule K (ι → K))

theorem linearIndependent_basisOf : LinearIndependent K (basisOf W).row :=
  (linearIndependent_indepIdx (projOf W).row).comp _ (Fin.cast_injective _)

theorem span_basisOf : span K (Set.range (basisOf W).row) = W := by
  conv_rhs => rw [← span_projOf W, ← span_indepIdx]
  exact congrArg _
    ((finCongr (congrArg (fun X : Submodule K (ι → K) => finrank K X) (span_projOf W).symm)).surjective.range_comp
    ((projOf W).row ∘ indepIdx K (projOf W).row))

theorem basisOf_mem (a) : basisOf W a ∈ W := (span_basisOf W).le (subset_span ⟨a, rfl⟩)

end QL
