/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Dual.Duality
import QL.Lattice.Euclid.Flag.DualBasis
import QL.LinAlg.Saturated.Image

/-! # Sections as lattices inside subspaces -/

public section

namespace QL.Euclid

open Module
open scoped Pointwise InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {L W : Submodule ℤ V} {U : Submodule ℝ V}

/-- `L ∩ U`, inside the Euclidean space `U`. For `U = linearSpan L` this is `L` as a lattice of full rank in its
span. -/
@[expose] def cut (U : Submodule ℝ V) (L : Submodule ℤ V) : Submodule ℤ U := L.comap (U.subtype.restrictScalars ℤ)

instance [DiscreteTopology L] : DiscreteTopology (cut U L) :=
  DiscreteTopology.of_continuous_injective (f := fun x : cut U L => (⟨x.1.1, x.2⟩ : L)) (by fun_prop)
    fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun x : L => (x : V)) h))

theorem linearImage_cut (U : Submodule ℝ V) (L : Submodule ℤ V) :
    linearImage U.subtype (cut U L) = L ⊓ U.restrictScalars ℤ := by
  ext x
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact ⟨hy, y.2⟩, fun h => ⟨⟨x, h.2⟩, h.1, rfl⟩⟩

theorem linearImage_cut_of_le (h : linearSpan W ≤ U) : linearImage U.subtype (cut U W) = W :=
  (linearImage_cut _ _).trans (inf_eq_left.2 fun _ hx => h (Submodule.subset_span hx))

instance [DiscreteTopology L] : IsZLattice ℝ (cut (linearSpan L) L) :=
  ⟨Submodule.map_injective_of_injective (linearSpan L).injective_subtype <| by
    rw [← linearSpan_linearImage, Submodule.map_subtype_top]
    exact congrArg (linearSpan ·) (linearImage_cut_of_le le_rfl)⟩

theorem tsum_cut {α : Type*} [AddCommMonoid α] [TopologicalSpace α] (h : linearSpan W ≤ U) (f : V → α) :
    ∑' v : cut U W, f (v : U) = ∑' v : W, f v := by
  conv_rhs => rw [← linearImage_cut_of_le h, tsum_linearImage U.injective_subtype]
  rfl

theorem isometric_subtype {M : Submodule ℤ U} (h : IsDiscreteLattice M) : Isometric M (linearImage U.subtype M) :=
  h.isometric_map U.subtypeₗᵢ

theorem isometric_cut [DiscreteTopology W] (h : linearSpan W ≤ U) : Isometric (cut U W) W := by
  simpa only [linearImage_cut_of_le h] using isometric_subtype (M := cut U W) inferInstance

end QL.Euclid
