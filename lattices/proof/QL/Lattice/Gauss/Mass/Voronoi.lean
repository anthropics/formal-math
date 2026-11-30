/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Line
import QL.Lattice.Euclid.Short.Voronoi
import QL.Lattice.Gauss.Mass.Basic
import QL.Lattice.Torus.Haar

/-! # The Gaussian measure of the Voronoi cell [CDLP13, Lemma 3.4] -/

public section

namespace QL

open Euclid MeasureTheory

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] {Λ : Submodule ℤ F} {s : ℝ}

/-- The density of `D_s`. -/
private noncomputable def dens (s : ℝ) (x : F) : ENNReal := .ofReal (gaussianWeight s x / s ^ Module.finrank ℝ F)

private theorem gauss_eq (hs : 0 < s) : gaussianMeasure F s = volume.withDensity (dens s) :=
  gaussMeasure_eq_withDensity hs

/-- PAPER. [CDLP13, Lemma 3.4], the upper bound, which papers 1, 2 and 3 quote. -/
theorem gaussMeasure_voronoi_le (h : IsDiscreteLattice Λ) (_full : linearSpan Λ = ⊤) (hs : 0 < s) :
    (gaussianMeasure F s).real {w | ∀ y ∈ Λ, ‖w‖ ≤ ‖w - y‖} ≤ 1 / gaussianMass s (Λ : Set F) := by
  have : DiscreteTopology Λ := h
  have sum := summable_gaussianWeight_subset h hs subset_rfl
  have one : ∫⁻ x : F, dens s x = 1 := by
    rw [← measure_univ (μ := gaussianMeasure F s), gauss_eq hs, withDensity_apply _ .univ, Measure.restrict_univ]
  have : ENNReal.ofReal (gaussianMass s (Λ : Set F)) * gaussianMeasure F s (voronoi Λ) ≤ 1 := by
    rw [gaussianMass, ENNReal.ofReal_tsum_of_nonneg (fun _ => (gaussianWeight_pos ..).le) sum, ← ENNReal.tsum_mul_right,
      ← one, (isAddFundamentalDomain_voronoi (L := Λ)).lintegral_eq_tsum'']
    exact ENNReal.tsum_le_tsum fun y => gaussianWeight_mul_gaussianMeasure_le hs isClosed_voronoi.measurableSet
      (fun _ =>
      neg_mem_voronoi) y.1
  refine (le_div_iff₀' (sum.tsum_pos (fun _ => (gaussianWeight_pos ..).le) ⟨0, Λ.zero_mem⟩ (gaussianWeight_pos ..))).2
    ?_
  change gaussianMass s (Λ : Set F) * (gaussianMeasure F s (voronoi Λ)).toReal ≤ 1
  simpa [ENNReal.toReal_ofReal (gaussianMass_nonneg ..)] using ENNReal.toReal_mono ENNReal.one_ne_top this

end QL
