/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Short.Distance
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Geometry.Euclidean.PerpBisector

/-! # The Voronoi cell of a lattice -/

public section

namespace QL.Euclid

open MeasureTheory

variable {F : Type} [NormedAddCommGroup F] {L : Submodule ℤ F} {x : F}

/-- The Voronoi cell. -/
@[expose] def voronoi (L : Submodule ℤ F) : Set F := {x | ∀ v ∈ L, ‖x‖ ≤ ‖x - v‖}

theorem isClosed_voronoi : IsClosed (voronoi L) := by
  simp only [voronoi, Set.ofPred_forall]
  exact isClosed_iInter fun v => isClosed_iInter fun _ => isClosed_le (by fun_prop) (by fun_prop)

theorem neg_mem_voronoi : -x ∈ voronoi L ↔ x ∈ voronoi L := by
  have neg {x} (hx : x ∈ voronoi L) : -x ∈ voronoi L := fun v hv => by
    rw [← neg_add', norm_neg, norm_neg, ← sub_neg_eq_add]
    exact hx (-v) (neg_mem hv)
  exact ⟨fun hx => neg_neg x ▸ neg hx, neg⟩

variable [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [DiscreteTopology L]

/-- The cell tiles the space. -/
theorem isAddFundamentalDomain_voronoi [MeasurableSpace F] [BorelSpace F] :
    IsAddFundamentalDomain L (voronoi L) volume := by
  refine .mk'' isClosed_voronoi.measurableSet.nullMeasurableSet (ae_of_all _ fun x => ?_) (fun g hg => ?_)
    fun g => (measurePreserving_add_left volume (g : F)).quasiMeasurePreserving
  · obtain ⟨v, hv, closest⟩ := exists_closest (L := L) ‹_› x
    refine ⟨⟨-v, neg_mem hv⟩, fun w hw => ?_⟩
    change ‖-v + x‖ ≤ ‖-v + x - w‖
    rw [neg_add_eq_sub, sub_sub, norm_sub_rev, norm_sub_rev x, closest]
    exact distanceTo_le (add_mem hv hw) x
  · refine measure_mono_null (t := AffineSubspace.perpBisector (0 : F) g) ?_
      (Measure.addHaar_affineSubspace _ _ fun h => hg (Subtype.ext (AffineSubspace.perpBisector_eq_top.1 h).symm))
    rintro _ ⟨⟨x, hx, rfl⟩, hx'⟩
    change (g : F) + x ∈ AffineSubspace.perpBisector (0 : F) g
    have near_zero : ‖(g : F) + x‖ ≤ ‖(g : F) + x - g‖ := hx' g g.2
    have near_g : ‖x‖ ≤ ‖x - -g‖ := hx _ (neg_mem g.2)
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq, dist_zero_right, dist_eq_norm]
    rw [sub_neg_eq_add, add_comm] at near_g
    exact near_zero.antisymm ((add_sub_cancel_left (g : F) x).symm ▸ near_g)

end QL.Euclid
