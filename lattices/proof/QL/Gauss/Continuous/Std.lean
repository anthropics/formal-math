/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Line
import QL.Analysis.Measure.Inequalities
import QL.Analysis.Measure.Integrable
import Mathlib.Probability.Distributions.Gaussian.Fernique
import QL.Num.Field.Inequality

/-! # The standard Gaussian measure `stdGaussian E`; on the line it is `gaussianReal 0 1` -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Real Set Module Common
open scoped RealInnerProductSpace

/-! ## The line -/

theorem stdGaussian_real : stdGaussian ℝ = gaussianReal 0 1 := by
  rw [← gaussianMeasure_sqrt_two_pi, gaussianMeasure_real, realGaussian_sqrt_two_pi]

/-! ## Euclidean spaces -/

variable {E E' : Type} [NormedAddCommGroup E] [NormedAddCommGroup E']

/-- The density, up to the factor `(2π)^{-n/2}`. -/
theorem gaussianWeight_sqrt_two_pi (x : E) : gaussianWeight √(2 * π) x = exp (-‖x‖ ^ 2 / 2) := by
  rw [gaussianWeight, sq_sqrt two_pi_pos.le]
  congr 1
  field

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']

instance : (stdGaussian E).IsNegInvariant := gaussianMeasure_sqrt_two_pi (F := E) ▸ inferInstance

theorem integrable_inner_stdGaussian (v : E) : Integrable (fun x => ⟪x, v⟫) (stdGaussian E) :=
  IsGaussian.integrable_id.inner_const v

theorem integral_inner_stdGaussian (v : E) : ∫ x, ⟪x, v⟫ ∂stdGaussian E = 0 := by
  simp only [real_inner_comm v]
  exact integral_strongDual_stdGaussian (innerSL ℝ v)

theorem integral_iSup_inner_nonneg {ι : Type} [Finite ι] (t : ι → E) : 0 ≤ ∫ g, ⨆ i, ⟪g, t i⟫ ∂stdGaussian E := by
  cases isEmpty_or_nonempty ι
  · simp
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (integral_inner_stdGaussian (t i)).symm.trans_le (integral_mono (integrable_inner_stdGaussian _)
    (integrable_iSup fun i => integrable_inner_stdGaussian _) fun g => Finite.le_ciSup (fun i => ⟪g, t i⟫) i)

/-- A vector of independent standard normal variables is a standard Gaussian vector. -/
theorem measurePreserving_toLp_stdGaussian {ι : Type} [Fintype ι] :
    MeasurePreserving (WithLp.toLp 2) (Measure.pi fun _ => gaussianReal 0 1) (stdGaussian (EuclideanSpace ℝ ι)) :=
  ⟨by fun_prop, map_pi_eq_stdGaussian⟩

/-- The two components of a standard Gaussian vector are independent standard Gaussian vectors. -/
theorem measurePreserving_ofLp_stdGaussian :
    MeasurePreserving WithLp.ofLp (stdGaussian (WithLp 2 (E × E'))) ((stdGaussian E).prod (stdGaussian E')) := by
  simp only [← gaussianMeasure_sqrt_two_pi]
  exact .symm (MeasurableEquiv.toLp 2 _) (measurePreserving_toLp_gaussianMeasure _)

theorem measurePreserving_fst_stdGaussian :
    MeasurePreserving (fun ω : WithLp 2 (E × E') => ω.fst) (stdGaussian _) (stdGaussian E) :=
  measurePreserving_fst.comp measurePreserving_ofLp_stdGaussian

theorem measurePreserving_snd_stdGaussian :
    MeasurePreserving (fun ω : WithLp 2 (E × E') => ω.snd) (stdGaussian _) (stdGaussian E') :=
  measurePreserving_snd.comp measurePreserving_ofLp_stdGaussian

theorem integral_norm_sq_stdGaussian : ∫ x, ‖x‖ ^ 2 ∂stdGaussian E = finrank ℝ E := by
  rw [← gaussianMeasure_sqrt_two_pi, integral_norm_sq_gaussianMeasure, sq_sqrt two_pi_pos.le,
    mul_div_cancel_right₀ _ two_pi_pos.ne']

/-- `(E ‖g‖)² ≤ E ‖g‖² = n`. -/
theorem integral_norm_stdGaussian_le : ∫ x, ‖x‖ ∂stdGaussian E ≤ √(finrank ℝ E) :=
  integral_norm_sq_stdGaussian (E := E) ▸ integral_le_sqrt IsGaussian.memLp_two_id.norm

/-! ## Shifts -/

/-- The measure of a translate of a symmetric set. -/
theorem exp_mul_stdGaussian_le {K : Set E} (hK : MeasurableSet K) (hn : ∀ x ∈ K, -x ∈ K) (v : E) :
    exp (-‖v‖ ^ 2 / 2) * (stdGaussian E).real K ≤ (stdGaussian E).real {x | x - v ∈ K} := by
  have hs : 0 < √(2 * π) := by positivity
  have bound := gaussianWeight_mul_gaussianMeasure_le hs hK (fun x => ⟨fun h => by simpa using hn _ h, hn x⟩) v
  have shift : ∫⁻ x in K, .ofReal (gaussianWeight √(2 * π) (v + x) / √(2 * π) ^ finrank ℝ E) =
      gaussianMeasure E √(2 * π) {x | x - v ∈ K} := by
    rw [gaussianMeasure_apply hs (by exact measurable_sub_const v hK),
      ← (measurePreserving_add_left volume v).setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft v) _
        {x | x - v ∈ K}]
    simp [preimage]
  rw [gaussianWeight_sqrt_two_pi, shift, gaussianMeasure_sqrt_two_pi] at bound
  simpa [Measure.real, ENNReal.toReal_ofReal (exp_pos _).le] using ENNReal.toReal_mono (measure_ne_top _ _) bound

end QL
