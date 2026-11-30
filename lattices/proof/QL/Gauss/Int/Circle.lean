/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Measure.DensityMod
public import QL.Gauss.Continuous.Line
public import QL.Prob.Distance.Measure
public import Mathlib.Analysis.Fourier.AddCircle
import QL.Gauss.Int.Mass
import QL.Prob.Measure.Density

/-! # The Gaussian modulo `1` -/

public section

namespace QL.Common

open MeasureTheory ProbabilityTheory
open scoped ENNReal Real InnerProductSpace

variable {α c s : ℝ}

instance : IsProbabilityMeasure (Lwe.torusNoise α) := by
  unfold Lwe.torusNoise
  infer_instance

/-- The density of `Ψ_α` is `ρ_α(ℤ + x)/α`. -/
theorem torusNoise_eq_withDensity (hα : 0 < α) :
    Lwe.torusNoise α = volume.withDensity fun t => .ofReal (intMass α (-t.out) / α) := by
  rw [Lwe.torusNoise, realGaussian_eq_withDensity hα, unfolds_coe.map_withDensity (by fun_prop)]
  congr with t
  rw [intMass, gaussianSum, ← tsum_div_const, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    ((gaussSummable_int hα _).div_const _), lintegral_sum_measure]
  exact ((Equiv.ofInjective (· • (1 : ℝ)) (zsmul_left_strictMono one_pos).injective).tsum_eq _).symm.trans
    (by simp [QL.gaussianWeight])

/-- The density of `Ψ_α` is at most `c` if `ρ_α(ℤ + x) ≤ c α`. -/
private theorem torusNoise_le_of_le (hα : 0 < α) (h : ∀ x, intMass α x ≤ c * α) (B : Set UnitAddCircle) :
    Lwe.torusNoise α B ≤ .ofReal c * volume B := by
  rw [torusNoise_eq_withDensity hα, ← smul_eq_mul, ← Measure.smul_apply, ← withDensity_const]
  exact withDensity_ofReal_mono (fun t => (div_le_iff₀ hα).2 (h _)) B

/-- The density of `Ψ_α` is at most `1 + 1/α`. -/
theorem torusNoise_le (hα : 0 < α) (B : Set UnitAddCircle) : Lwe.torusNoise α B ≤ .ofReal (1 + 1 / α) * volume B :=
  torusNoise_le_of_le hα (fun x => (intMass_le_one_add hα x).trans_eq (by field)) B

/-- Errors of a width above the smoothing parameter of `ℤ` are close to uniform (PRS17 Lemma 2.5). -/
theorem tv_torusNoise_le {ε : ℝ} (hα : 0 < α) (smooth : intMass α⁻¹ 0 - 1 ≤ ε) :
    (Lwe.torusNoise α).totalVariation volume ≤ ε / 2 := by
  refine Measure.tv_le_half _ _ fun B hB => ?_
  simp only [torusNoise_eq_withDensity hα, withDensity_apply _ hB, ← setLIntegral_const]
  exact ⟨lintegral_mono fun t => ENNReal.ofReal_le_ofReal ((le_div_iff₀ hα).2 (intMass_mem_Icc hα smooth _).1),
    lintegral_mono fun t => ENNReal.ofReal_le_ofReal ((div_le_iff₀ hα).2 (intMass_mem_Icc hα smooth _).2)⟩

/-- The Fourier coefficients of `Ψ_α`. -/
theorem integral_fourier_torusNoise (α : ℝ) (j : ℤ) :
    ∫ t, fourier j t ∂Lwe.torusNoise α = (Real.exp (-π * α ^ 2 * j ^ 2) : ℝ) := by
  rw [Lwe.torusNoise, integral_map (by fun_prop) (by fun_prop)]
  have := charFun_realGaussian α (2 * π * j)
  rw [charFun_apply_real, show -(α ^ 2 * (2 * π * j) ^ 2 / (4 * π)) = -π * α ^ 2 * j ^ 2 by field] at this
  refine .trans (congrArg _ (funext fun x => ?_)) this
  rw [fourier_coe_apply]
  congr 1
  push_cast
  ring

theorem torusNoise_prod_map_add (α β : ℝ) :
    ((Lwe.torusNoise α).prod (Lwe.torusNoise β)).map (fun x => x.1 + x.2) = Lwe.torusNoise √(α ^ 2 + β ^ 2) := by
  rw [Lwe.torusNoise, Lwe.torusNoise, Lwe.torusNoise, ← realGaussian_conv, Measure.conv,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The density of `ν_s` modulo `1` is `ρ_s(ℤ + x)/s`. -/
theorem densityMod_realGaussian_of_le (hs : 0 < s) (h : ∀ x, intMass s x ≤ c * s) : DensityMod (realGaussian s) (↑) c :=
  ⟨by fun_prop, fun S hS => (Measure.map_apply (by fun_prop) hS).ge.trans (torusNoise_le_of_le hs h S)⟩

theorem densityMod_realGaussian (hs : 0 < s) : DensityMod (realGaussian s) (↑) (1 + 1 / s) :=
  densityMod_realGaussian_of_le hs fun x => (intMass_le_one_add hs x).trans_eq (by field)

/-- A linear form of a Gaussian vector. -/
theorem densityMod_inner {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {v : V} (pos : 0 < s * ‖v‖) :
    DensityMod (gaussianMeasure V s) (⟪v, ·⟫_ℝ) (1 + 1 / (s * ‖v‖)) :=
  (densityMod_realGaussian pos).comp ⟨by fun_prop, gaussianMeasure_map_inner s v⟩

end QL.Common
