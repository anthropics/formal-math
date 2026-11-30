/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Sub.Quot
public import QL.Lattice.Euclid.Short.Minima

/-! # Distances and minima of the projections of a lattice -/

public section

namespace QL.Euclid

open Submodule InnerProductSpace Module

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {L M : Submodule ℤ F}
  {i j : ℕ}

theorem distanceTo_along_le (M L : Submodule ℤ F) (t : F) :
    Metric.infDist (projAlong M t) (quotientLattice M L) ≤ Metric.infDist t L := by
  simpa using! distanceTo_map_le (projAlong M) zero_le_one (by simpa using norm_projAlong_le _) L t

/-- Projecting along a space of dimension at most `j` shifts the successive minima by at most `j` places. -/
theorem lam_along_le (h : IsDiscreteLattice L) (dim : finrank ℝ (linearSpan M) ≤ j) (le : i + j ≤ latticeRank L) :
    successiveMinimum (quotientLattice M L) i ≤ successiveMinimum L (i + j) := by
  obtain rfl | pos := i.eq_zero_or_pos
  · simpa using lam_nonneg ..
  let short := span ℝ {x | x ∈ L ∧ ‖x‖ ≤ successiveMinimum L (i + j)}
  have many : i + j ≤ finrank ℝ short := (lam_le_iff h (by omega) le).1 le_rfl
  have split := (projAlong M).finrank_map_add_finrank_inf_ker short
  have lost : finrank ℝ (short ⊓ (projAlong M).ker :) ≤ j :=
    (finrank_mono (inf_le_right.trans fun _ => projAlong_eq_zero_iff.1)).trans dim
  refine lam_le_of_le_finrank pos ((show i ≤ finrank ℝ (short.map (projAlong M)) by omega).trans (finrank_mono ?_))
  rw [map_span]
  exact span_mono (Set.image_subset_iff.2 fun x hx => ⟨⟨x, hx.1, rfl⟩, (norm_projAlong_le _ x).trans hx.2⟩)

end QL.Euclid
