/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Line
import QL.Gauss.Inequality.Prekopa
import Mathlib.Probability.Distributions.Gaussian.Fernique
import QL.Num.Logs.Basic
import QL.Prob.Measure.Subgaussian

/-! # Concentration of Lipschitz functions of a Gaussian vector -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Real Set Module Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E]

/-- Concentration: a centered Lipschitz function of a Gaussian vector is subgaussian. -/
theorem hasSubgaussianMGF_stdGaussian {F : E → ℝ} {K : ℝ≥0} (hF : LipschitzWith K F) :
    HasSubgaussianMGF (fun x => F x - ∫ y, F y ∂stdGaussian E) (K ^ 2) (stdGaussian E) := by
  set m := ∫ y, F y ∂stdGaussian E
  have hc := hF.continuous
  have int (t : ℝ) : Integrable (fun x => exp (t * (F x - m))) (stdGaussian E) := by
    refine (((Mild.exp_mul_norm (|t| * K)).integrable (by fun_prop)).const_mul (exp (|t| * |F 0 - m|))).mono'
      (by fun_prop) (.of_forall fun x => ?_)
    have growth : |F x - m| ≤ |F 0 - m| + K * ‖x‖ := by
      have lip : |F x - F 0| ≤ K * ‖x‖ := by simpa [Real.dist_eq] using hF.dist_le_mul x 0
      linarith [abs_sub_le (F x) (F 0) m]
    rw [norm_of_nonneg (exp_pos _).le]
    logs [(le_abs_self _).trans_eq (abs_mul t (F x - m))]
  refine ⟨int, fun t => ?_⟩
  have mgf_le (b : ℝ) (hb : b ∈ Ioo (0 : ℝ) 1) :
      mgf (fun x => F x - m) (stdGaussian E) t ≤ exp (K ^ 2 * t ^ 2 / 2 / b) := by
    have rest_pos : 0 < 1 - b := sub_pos.2 hb.2
    have b_pos : 0 < b := hb.1
    rw [← ENNReal.ofReal_le_ofReal_iff (exp_pos _).le, mgf,
      ofReal_integral_eq_lintegral_ofReal (int t) (.of_forall fun _ => (exp_pos _).le)]
    refine lintegral_le_of_centered (c := -((1 - b) / b * t)) (integrable_of_lipschitz hF) rest_pos b_pos (by ring)
      fun x y => ?_
    simp only [ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    refine ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)
    have lip : t * (F x - F y) ≤ |t| * (K * ‖x - y‖) :=
      (le_abs_self _).trans ((abs_mul ..).trans_le (by gcongr; simpa [dist_eq_norm] using hF.dist_le_mul x y))
    have amgm : |t| * (K * ‖x - y‖) ≤ b * ‖x - y‖ ^ 2 / 2 + K ^ 2 * t ^ 2 / 2 / b := by
      rw [← sq_abs t]
      field_simp
      linarith [sq_nonneg (b * ‖x - y‖ - |t| * K)]
    calc _ = (1 - b) * (t * (F x - F y)) := by field_simp; ring
      _ ≤ (1 - b) * (b * ‖x - y‖ ^ 2 / 2 + K ^ 2 * t ^ 2 / 2 / b) := by gcongr; exact lip.trans amgm
      _ = _ := by ring
  have lim : Tendsto (fun b : ℝ => exp (K ^ 2 * t ^ 2 / 2 / b)) (𝓝[<] 1) (𝓝 (exp (K ^ 2 * t ^ 2 / 2 / 1))) :=
    (ContinuousAt.tendsto (by fun_prop (disch := simp))).mono_left nhdsWithin_le_nhds
  simpa using ge_of_tendsto lim (mem_of_superset (Ioo_mem_nhdsLT one_pos) mgf_le)

/-- Concentration of a 1-Lipschitz function about its mean. -/
theorem concentration {F : E → ℝ} (hF : LipschitzWith 1 F) {t : ℝ} (ht : 0 ≤ t) :
    (stdGaussian E).real {x | ∫ y, F y ∂stdGaussian E + t ≤ F x} ≤ exp (-t ^ 2 / 2) := by
  simpa [le_sub_iff_add_le'] using (hasSubgaussianMGF_stdGaussian hF).measure_ge_le ht

@[inherit_doc concentration]
theorem concentration_lt {F : E → ℝ} (hF : LipschitzWith 1 F) {t : ℝ} (ht : 0 < t) :
    (stdGaussian E).real {x | ∫ y, F y ∂stdGaussian E + t ≤ F x} < exp (-t ^ 2 / 2) := by
  simpa [le_sub_iff_add_le'] using measure_ge_lt_of_subgaussian (hF.continuous.measurable.sub_const _)
    (by simpa using hasSubgaussianMGF_stdGaussian hF) ht

/-- The maximum of `m` centered Lipschitz functions of a Gaussian vector. -/
theorem integral_iSup_sub_le {ι : Type} [Fintype ι] [Nonempty ι] {F : ι → E → ℝ} {K : ℝ≥0}
    (hF : ∀ i, LipschitzWith K (F i)) :
    ∫ x, ⨆ i, (F i x - ∫ y, F i y ∂stdGaussian E) ∂stdGaussian E ≤ K * √(2 * log (Fintype.card ι)) :=
  integral_iSup_le_of_subgaussian fun i => hasSubgaussianMGF_stdGaussian (hF i)

end QL
