/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Volume.Covolume

/-! # Subgroups of a free group that is placed in a Euclidean space -/

public section

namespace QL.Euclid

open Module

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {G κ : Type} [AddCommGroup G] [Fintype κ] (e : Basis κ ℤ G) {φ : G →ₗ[ℤ] F}
  (indep : LinearIndependent ℝ fun k => φ (e k)) {N : Submodule ℤ G}
include indep

omit [FiniteDimensional ℝ F] [Fintype κ] in
theorem isBasis_map_top : IsBasis (fun k => φ (e k)) (Submodule.map φ ⊤) :=
  ⟨indep, by rw [← e.span_eq, Submodule.map_span, ← Set.range_comp']⟩

omit [Fintype κ] in
theorem isLat_map (N : Submodule ℤ G) : IsDiscreteLattice (N.map φ) :=
  (isBasis_map_top e indep).isLat.mono (Submodule.map_mono le_top)

omit [FiniteDimensional ℝ F] [Fintype κ] in
theorem relIndex_map (N : Submodule ℤ G) :
    (N.map φ).toAddSubgroup.relIndex (Submodule.map φ ⊤).toAddSubgroup = N.toAddSubgroup.index :=
  (AddSubgroup.relIndex_map_map_of_injective (f := φ.toAddMonoidHom) N.toAddSubgroup ⊤
    (LinearMap.injective_of_linearIndependent e.span_eq (indep.restrict_scalars' ℤ))).trans
    (AddSubgroup.relIndex_top_right _)

theorem rk_map (hN : N.toAddSubgroup.index ≠ 0) : latticeRank (N.map φ) = Fintype.card κ :=
  have top := isBasis_map_top e indep
  (top.isLat.rk_eq_of_relIndex (Submodule.map_mono le_top)
  ((relIndex_map e indep N).trans_ne hN)).trans top.latticeRank_eq_card

theorem covol_map (hN : N.toAddSubgroup.index ≠ 0) :
    covolume (N.map φ) = N.toAddSubgroup.index * covolume (spannedLattice fun k => φ (e k)) := by
  have top := isBasis_map_top e indep
  rw [top.spannedLattice_eq, top.isLat.covol_eq_relIndex_mul (Submodule.map_mono le_top)
    ((rk_map e indep hN).trans top.latticeRank_eq_card.symm), relIndex_map e indep]

end QL.Euclid
