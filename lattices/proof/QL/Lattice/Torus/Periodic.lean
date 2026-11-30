/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Math.Torus
public import QL.Lattice.Euclid.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Quotient

/-! # The torus `V / L` and the periodic functions -/

public section

namespace QL.Euclid

open MeasureTheory

variable {V : Type} [NormedAddCommGroup V] {L : Submodule ℤ V}

theorem pr_add_mem {v : V} (hv : v ∈ L) (y : V) : pr L (y + v) = pr L y := by simp [hv]

theorem pr_mem_add {v : V} (hv : v ∈ L) (y : V) : pr L (v + y) = pr L y := by simp [hv]

theorem periodic_tsum {α : Type} [AddCommMonoid α] [TopologicalSpace α] (p : V → α) :
    Periodic L fun y => ∑' v : L, p (v + y) := fun w hw y => by
  beta_reduce
  rw [← (Equiv.addRight (⟨w, hw⟩ : L)).tsum_eq fun v : L => p (v + y)]
  simp [add_assoc, add_comm y w]

theorem Periodic.out {α : Type} {f : V → α} (hf : Periodic L f) (y : V) : f (pr L y).out = f y := by
  obtain ⟨h, hh⟩ := QuotientAddGroup.mk_out_eq_add L.toAddSubgroup y
  rw [hh, hf _ h.2]

theorem Periodic.continuous_out {α : Type} [TopologicalSpace α] {f : V → α} (hf : Periodic L f) (hc : Continuous f) :
    Continuous fun t : Torus L => f t.out :=
  (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.2 (hc.congr fun y => (hf.out y).symm)

section
variable [MeasurableSpace V]

@[fun_prop] theorem measurable_pr : Measurable (pr L) := QuotientAddGroup.measurable_coe

theorem Periodic.measurable_out {α : Type} [MeasurableSpace α] {f : V → α} (hf : Periodic L f) (hm : Measurable f) :
    Measurable fun t : Torus L => f t.out :=
  QuotientAddGroup.measurable_from_quotient.2 (by simpa only [Function.comp_def, hf.out] using hm)

/-- A periodic function is integrated on the torus. -/
theorem Periodic.integral_map_pr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : V → E} (hf : Periodic L f) (hm : Measurable f) (μ : Measure V) :
    ∫ t, f t.out ∂μ.map (pr L) = ∫ x, f x ∂μ := by
  rw [integral_map measurable_pr.aemeasurable (hf.measurable_out hm).aestronglyMeasurable]
  simp only [hf.out]

end

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

instance : CompactSpace (Torus L) := ⟨by
  rw [← QuotientAddGroup.mk_surjective.range_eq]
  exact IsZLattice.isCompact_range_of_periodic L (pr L) QuotientAddGroup.continuous_mk fun z _ hw => pr_add_mem hw z⟩

variable [MeasurableSpace V] [BorelSpace V]

instance : BorelSpace (Torus L) := QuotientAddGroup.borelSpace

end QL.Euclid
