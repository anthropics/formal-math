/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Prob.Distance.Measure
import QL.Prob.Measure.Density
public import QLStatement.Base.Math.Mixture
public import QL.Tactic.Small
public import PaperDetails.Common.Mixtures

/-! # The statistical distance of measures with densities (Scheffé) -/

public section

namespace MeasureTheory.Measure

variable {α : Type*} [MeasurableSpace α] {μ ν m : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

section Densities

variable {p q : α → ℝ} (hμ : μ = m.withDensity fun x => .ofReal (p x)) (hν : ν = m.withDensity fun x => .ofReal (q x))
include hμ hν

/-- The distance is attained on a set where the first density is the larger. -/
theorem tv_eq_of_densities {H : Set α} (hH : MeasurableSet H) (inside : ∀ x ∈ H, q x ≤ p x)
    (outside : ∀ x ∉ H, p x ≤ q x) : μ.totalVariation ν = μ.real H - ν.real H := by
  refine le_antisymm (tv_le_of_real_le _ _ fun B hB => ?_) (by linarith [real_le_add_tv μ ν hH])
  have off : μ.real (B \ H) ≤ ν.real (B \ H) := ENNReal.toReal_mono (measure_ne_top _ _) <| by
    rw [hμ, hν, withDensity_apply _ (hB.diff hH), withDensity_apply _ (hB.diff hH)]
    exact setLIntegral_mono' (hB.diff hH) fun x hx => ENNReal.ofReal_le_ofReal (outside x hx.2)
  have on : ν.real (H \ B) ≤ μ.real (H \ B) := ENNReal.toReal_mono (measure_ne_top _ _) <| by
    rw [hμ, hν, withDensity_apply _ (hH.diff hB), withDensity_apply _ (hH.diff hB)]
    exact setLIntegral_mono' (hH.diff hB) fun x hx => ENNReal.ofReal_le_ofReal (inside x hx.1)
  have splitB (κ : Measure α) [IsFiniteMeasure κ] := measureReal_inter_add_sdiff (μ := κ) (s := B) hH
  have splitH (κ : Measure α) [IsFiniteMeasure κ] := measureReal_inter_add_sdiff (μ := κ) (s := H) hB
  simp only [Set.inter_comm H] at splitH
  linarith [splitB μ, splitB ν, splitH μ, splitH ν]

/-- The distance is half the `L¹` distance of the densities. -/
theorem tv_eq_half_integral_of_densities (hp : Measurable p) (hq : Measurable q) (p_nonneg : ∀ x, 0 ≤ p x)
    (q_nonneg : ∀ x, 0 ≤ q x) : μ.totalVariation ν = (∫ x, |p x - q x| ∂m) / 2 := by
  subst hμ hν
  have int_p := integrable_density (m := m) hp p_nonneg
  have int_q := integrable_density (m := m) hq q_nonneg
  let H := {x | q x ≤ p x}
  have hH : MeasurableSet H := measurableSet_le hq hp
  have outside (x) (hx : x ∉ H) : p x ≤ q x := le_of_not_ge hx
  rw [tv_eq_of_densities rfl rfl hH (fun _ => id) outside, ← integral_add_compl hH (int_p.sub' int_q).abs,
    setIntegral_congr_fun hH fun x hx => abs_of_nonneg (sub_nonneg.2 hx),
    setIntegral_congr_fun hH.compl fun x hx => (abs_sub_comm ..).trans (abs_of_nonneg (sub_nonneg.2 (outside x hx))),
    integral_sub int_p.integrableOn int_q.integrableOn, integral_sub int_q.integrableOn int_p.integrableOn]
  simp only [← measureReal_withDensity_ofReal hp p_nonneg, ← measureReal_withDensity_ofReal hq q_nonneg, hH, hH.compl,
    probReal_compl_eq_one_sub hH]
  ring

end Densities

/-- PAPER. P04 Section 2.1: the statistical distance is half the `L¹` distance, of the densities with respect to any
common measure `m`. -/
theorem tv_eq_half_integral {α : Type*} [MeasurableSpace α] (μ ν m : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] [SigmaFinite m] (hμ : μ ≪ m) (hν : ν ≪ m) :
    μ.totalVariation ν = 1 / 2 * ∫ x, |(μ.rnDeriv m x).toReal - (ν.rnDeriv m x).toReal| ∂m := by
  have density (κ : Measure α) [IsFiniteMeasure κ] (h : κ ≪ m) :
      κ = m.withDensity fun x => .ofReal (κ.rnDeriv m x).toReal :=
    (withDensity_rnDeriv_eq κ m h).symm.trans
      (withDensity_congr_ae ((rnDeriv_ne_top κ m).mono fun _ hx => (ENNReal.ofReal_toReal hx).symm))
  rw [tv_eq_half_integral_of_densities (density μ hμ) (density ν hν) (by fun_prop) (by fun_prop)
    (fun _ => ENNReal.toReal_nonneg) fun _ => ENNReal.toReal_nonneg, one_div, div_eq_inv_mul]

end MeasureTheory.Measure
