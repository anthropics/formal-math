/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Lattice.Euclid.Basic
import QL.Comb.Sequence

/-! # The distance to a lattice, in any norm -/

public section

namespace QL.Euclid

open Module Submodule Set

variable {E E' : Type} [NormedAddCommGroup E] [NormedAddCommGroup E'] {L : Submodule ℤ E} {r c : ℝ} {t x : E}

@[sign] theorem distanceTo_nonneg (L : Submodule ℤ E) (t : E) : 0 ≤ Metric.infDist t L :=
  Metric.infDist_nonneg

theorem distanceTo_le (hx : x ∈ L) (t : E) : Metric.infDist t L ≤ ‖x - t‖ :=
  (Metric.infDist_le_dist_of_mem hx).trans_eq (dist_eq_norm' ..)

theorem le_distanceTo_iff : r ≤ Metric.infDist t L ↔ ∀ x ∈ L, r ≤ ‖x - t‖ := by
  simp only [Metric.le_infDist ⟨0, L.zero_mem⟩, dist_eq_norm', SetLike.mem_coe]

theorem distanceTo_neg (L : Submodule ℤ E) (t : E) : Metric.infDist (-t) L = Metric.infDist t L := by
  have key (t : E) : Metric.infDist (-t) L ≤ Metric.infDist t L :=
    le_distanceTo_iff.2 fun x hx => (distanceTo_le (neg_mem hx) _).trans_eq (by rw [← neg_sub', norm_neg])
  exact (key t).antisymm (by simpa using key (-t))

variable [NormedSpace ℝ E] [NormedSpace ℝ E']

/-- A map that multiplies norms by at most `c`. -/
theorem distanceTo_map_le (f : E →ₗ[ℝ] E') (hc : 0 ≤ c) (hf : ∀ x, ‖f x‖ ≤ c * ‖x‖) (L : Submodule ℤ E) (t : E) :
    Metric.infDist (f t) (linearImage f L) ≤ c * Metric.infDist t L := by
  have key (x) (hx : x ∈ L) : Metric.infDist (f t) (linearImage f L) ≤ c * ‖x - t‖ :=
    (distanceTo_le (mem_map_of_mem hx) _).trans (by simpa using hf (x - t))
  rcases hc.eq_or_lt with rfl | hc
  · simpa using key 0 L.zero_mem
  · exact (div_le_iff₀' hc).1 (le_distanceTo_iff.2 fun x hx => (div_le_iff₀' hc).2 (key x hx))

variable [FiniteDimensional ℝ E]

/-- A nonempty set of lattice vectors has a member nearest to `t`. -/
theorem IsDiscreteLattice.exists_nearest (h : IsDiscreteLattice L) {s : Set E} (hs : s ⊆ L) (ne : s.Nonempty) (t : E) :
    ∃ x ∈ s, ∀ y ∈ s, ‖x - t‖ ≤ ‖y - t‖ := by
  obtain ⟨u, hu⟩ := ne
  exact exists_min_of_finite_le (‖· - t‖) hu ((h.finite_norm_sub_le t _).subset fun _ hx => ⟨hs hx.1, hx.2⟩)

/-- A closest vector exists. -/
theorem exists_closest (h : IsDiscreteLattice L) (t : E) : ∃ x ∈ L, ‖x - t‖ = Metric.infDist t L :=
  have ⟨x, hx, least⟩ := h.exists_nearest subset_rfl ⟨0, L.zero_mem⟩ t
  ⟨x, hx, (le_distanceTo_iff.2 least).antisymm (distanceTo_le hx t)⟩

theorem distanceTo_le_iff (h : IsDiscreteLattice L) : Metric.infDist t L ≤ r ↔ ∃ x ∈ L, ‖x - t‖ ≤ r :=
  have ⟨x, hx, e⟩ := exists_closest h t
  ⟨fun le => ⟨x, hx, e ▸ le⟩, fun ⟨_, hy, le⟩ => (distanceTo_le hy t).trans le⟩

end QL.Euclid
