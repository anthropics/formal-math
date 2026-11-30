/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.LinAlg.Span.Rows
import Mathlib.RingTheory.Localization.Module
import QL.LinAlg.Field.Rank

/-! # Nonsingular minors of matrices over a domain, by the field of fractions -/

public section

namespace Matrix

open Module

variable {R ι κ : Type*} [CommRing R] [IsDomain R]

/-- A matrix with independent columns has a nonsingular maximal minor. -/
theorem exists_det_submatrix_ne_zero [Fintype κ] [DecidableEq κ] {A : Matrix ι κ R}
    (h : LinearIndependent R A.col) : ∃ e : κ → ι, (A.submatrix e id).det ≠ 0 := by
  let F := FractionRing R
  let f := algebraMap R F
  have cols : LinearIndependent F (A.map f).col := (LinearIndependent.iff_fractionRing R F).1
    (h.map' ((Algebra.linearMap R F).compLeft ι) (LinearMap.ker_eq_bot.2 (IsFractionRing.injective R F).comp_left))
  obtain ⟨σ, a, -, span_eq, ind⟩ := exists_linearIndependent' F (A.map f).row
  let e := (Pi.basisFun F κ).indexEquiv (Basis.mk ind (span_eq.trans (span_row_eq_top_iff.2 cols)).ge)
  have unit : IsUnit (f.mapMatrix (A.submatrix (a ∘ e) id)) :=
    linearIndependent_rows_iff_isUnit.1 (ind.comp e e.injective)
  exact ⟨a ∘ e, fun zero => ((isUnit_iff_isUnit_det _).1 unit).ne_zero (by rw [← f.map_det, zero, map_zero])⟩

/-- If no hyperplane contains `S`, then `S` contains a family of full rank. -/
theorem exists_det_ne_zero_of_forall_dotProduct [Fintype ι] [DecidableEq ι] {S : Set (ι → R)}
    (h : ∀ w : ι → R, w ≠ 0 → ∃ y ∈ S, y ⬝ᵥ w ≠ 0) : ∃ W : Matrix ι ι R, W.det ≠ 0 ∧ ∀ i, W i ∈ S := by
  obtain ⟨e, he⟩ := exists_det_submatrix_ne_zero (A := (of (↑) : Matrix S ι R)) <| not_not.1 fun dep =>
    have ⟨w, ne, hw⟩ := not_linearIndependent_col_iff.1 dep
    have ⟨y, hy, ne'⟩ := h w ne
    ne' (congrFun hw ⟨y, hy⟩)
  exact ⟨_, he, fun i => (e i).2⟩

end Matrix
