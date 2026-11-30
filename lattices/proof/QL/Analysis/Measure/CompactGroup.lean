/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Instances.Matrix
public import QL.Tactic.Small
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Compact groups and means over them -/

public section

namespace QL

open Matrix MeasureTheory

instance compactSpace_unitaryGroup {ι : Type} [Fintype ι] [DecidableEq ι] : CompactSpace (unitaryGroup ι ℂ) := by
  refine (isCompact_iff_compactSpace (s := (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)))).1 <|
    IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      isCompact_closedBall (0 : ℂ) 1) ?_ fun U hU i _ j _ => by simpa using entry_norm_bound_of_unitary hU i j
  rw [show (unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) = (fun U => U * star U) ⁻¹' {1} from
    Set.ext fun U => mem_unitaryGroup_iff]
  exact isClosed_singleton.preimage (by fun_prop)

/-- A compact group has an invariant probability measure. -/
theorem exists_invariant_prob (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] : ∃ μ : Measure G, IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant :=
  ⟨.haarMeasure ⊤, ⟨Measure.haarMeasure_self⟩, inferInstance⟩

variable {G : Type} [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
  [IsProbabilityMeasure μ]

/-- A linear map commutes with the mean. -/
theorem map_mean {𝕜 W W' : Type} [RCLike 𝕜] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace ℝ W]
    [FiniteDimensional 𝕜 W] [NormedAddCommGroup W'] [NormedSpace 𝕜 W'] [NormedSpace ℝ W'] [CompleteSpace W']
    (L : W →ₗ[𝕜] W') {f : G → W} (hf : Continuous f) : L (∫ γ, f γ ∂μ) = ∫ γ, L (f γ) ∂μ :=
  have := FiniteDimensional.complete 𝕜 W
  (L.toContinuousLinearMap.integral_comp_comm (hf.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

end QL
