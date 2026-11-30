/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Image

/-! # Lattices of full rank

`IsFullRankLattice L` is the proposition; Mathlib's classes `[DiscreteTopology L] [IsZLattice ℝ L]` say the same. -/

public section

namespace QL.Euclid

open Module Submodule
open scoped Pointwise

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {L L' : Submodule ℤ E} {c : ℝ}

theorem IsFullRankLattice.isZLattice (h : IsFullRankLattice L) : ∃ _ : DiscreteTopology L, IsZLattice ℝ L :=
  have := h.isLattice
  ⟨this, ⟨h.top⟩⟩

theorem linearSpan_full (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] : linearSpan L = ⊤ :=
  IsZLattice.span_top

theorem isFullRankLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] : IsFullRankLattice L :=
  ⟨‹_›, linearSpan_full L⟩

theorem IsFullRankLattice.of_relIndex (h : IsFullRankLattice L) (le : L' ≤ L)
    (finite : L'.toAddSubgroup.relIndex L.toAddSubgroup ≠ 0) :
    IsFullRankLattice L' := ⟨h.isLattice.mono le, (linearSpan_eq_of_relIndex le finite).trans h.top⟩

variable [FiniteDimensional ℝ E]

protected theorem IsDiscreteLattice.isFullRankLattice (h : IsDiscreteLattice L) (e : latticeRank L = finrank ℝ E) :
    IsFullRankLattice L :=
  ⟨h, eq_top_of_finrank_eq (h.rk_eq_finrank_linearSpan ▸ e)⟩

theorem rk_full (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] : latticeRank L = finrank ℝ E :=
  ZLattice.rank ℝ L

namespace IsFullRankLattice

variable (h : IsFullRankLattice L)
include h

theorem rk_eq : latticeRank L = finrank ℝ E := h.isLattice.rk_eq_finrank h.top

theorem smul (hc : c ≠ 0) : IsFullRankLattice (c • L) := ⟨h.isLattice.smul c, (linearSpan_smul hc L).trans h.top⟩

protected theorem linearImage [FiniteDimensional ℝ F] {f : E →ₗ[ℝ] F} (hf : Function.Bijective f) :
    IsFullRankLattice (linearImage f L) :=
  ⟨h.isLattice.isLat_linearImage_of_injective hf.1, linearSpan_linearImage_of_surjective hf.2 h.top⟩

end IsFullRankLattice

theorem IsFullRankLattice.rk_eq_card {m : Type} [Fintype m] {L : Submodule ℤ (EuclideanSpace ℝ m)}
    (h : IsFullRankLattice L) :
    latticeRank L = Fintype.card m :=
  h.rk_eq.trans finrank_euclideanSpace

variable {n : ℕ} {L : Submodule ℤ (EuclideanSpace ℝ (Fin n))}

theorem IsFullRankLattice.rk_eq_fin (h : IsFullRankLattice L) : latticeRank L = n :=
  h.rk_eq_card.trans (Fintype.card_fin n)

theorem IsFullRankLattice.ne_bot_fin (h : IsFullRankLattice L) (hn : 1 ≤ n) : L ≠ ⊥ :=
  h.isLattice.rk_eq_zero_iff.not.1 (by rw [h.rk_eq_fin]; omega)

end QL.Euclid
