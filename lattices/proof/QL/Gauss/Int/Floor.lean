/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Perturb
public import QLStatement.Base.Math.Laws
public import QL.Prob.Laws.Image
public import Mathlib.MeasureTheory.Function.Floor
import QL.Prob.Pmf.Indep
import QL.Prob.Measure.Kernel
import QL.Prob.Distance.Mixture

/-! # The law of `⌊c + e⌋` for a Gaussian `e` on the line -/

public section

namespace QL.Common

open MeasureTheory Real

variable {s s' t : ℝ}

theorem toMeasure_floorLaw (s c : ℝ) : (floorLaw s c).toMeasure = (realGaussian s).map fun e => ⌊c + e⌋ :=
  Measure.toPMF_toMeasure _

theorem toMeasure_floorLaw_mul (a s c : ℝ) :
    (floorLaw (a * s) c).toMeasure = (realGaussian s).map fun e => ⌊c + a * e⌋ := by
  rw [toMeasure_floorLaw, ← realGaussian_map_const_mul, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

theorem floorLaw_mul_eq (a s c : ℝ) : floorLaw (a * s) c = discreteImage (realGaussian s) fun e => ⌊c + a * e⌋ := by
  rw [← PMF.toMeasure_inj, toMeasure_floorLaw_mul, toMeasure_discreteImage (by fun_prop)]

theorem floorLaw_eq (s c : ℝ) : floorLaw s c = discreteImage (realGaussian s) fun e => ⌊c + e⌋ := by
  simpa only [one_mul] using floorLaw_mul_eq 1 s c

private theorem fibers {f : ℝ → ℝ} (hf : Measurable f := by fun_prop) (z : ℤ) :
    MeasurableSet ((fun e => ⌊f e⌋) ⁻¹' {z}) := hf.floor (.singleton z)

theorem pr_floorLaw_mul (a s c : ℝ) (A : Set ℤ) :
    (floorLaw (a * s) c).prob A = (realGaussian s).real {e | ⌊c + a * e⌋ ∈ A} :=
  floorLaw_mul_eq a s c ▸ pr_discreteImage fibers A

theorem pr_floorLaw (s c : ℝ) (A : Set ℤ) : (floorLaw s c).prob A = (realGaussian s).real {e | ⌊c + e⌋ ∈ A} := by
  simpa only [one_mul] using pr_floorLaw_mul 1 s c A

/-- Independent coordinates. -/
theorem toMeasure_pi_floorLaw_mul {ι : Type} [Fintype ι] (a s c : ι → ℝ) :
    (PMF.pi fun i => floorLaw (a i * s i) (c i)).toMeasure =
      (Measure.pi fun i => realGaussian (s i)).map fun e i => ⌊c i + a i * e i⌋ := by
  simp only [PMF.toMeasure_pi, toMeasure_floorLaw_mul]
  exact (Measure.pi_map_pi fun _ => Measurable.aemeasurable (by fun_prop)).symm

theorem real_floorLaw (s c : ℝ) (z : ℤ) :
    (floorLaw s c).real z = (realGaussian s).real (Set.Ico (z - c) (z + 1 - c)) := by
  rw [← PMF.pr_singleton, pr_floorLaw]
  congr 1
  ext e
  simp [Int.floor_eq_iff, lt_sub_iff_add_lt', add_comm c]

/-- The rounded Gaussian. -/
theorem toMeasure_floorLaw_half (s : ℝ) : (floorLaw s (1 / 2)).toMeasure = (realGaussian s).map round := by
  simp only [toMeasure_floorLaw, funext round_eq, add_comm]

@[simp] theorem floorLaw_zero (c : ℝ) : floorLaw 0 c = .pure ⌊c⌋ := by
  rw [← PMF.toMeasure_inj, toMeasure_floorLaw, realGaussian_zero, Measure.map_dirac' (by fun_prop), add_zero,
    PMF.toMeasure_pure]

theorem floorLaw_add_int (s c : ℝ) (z : ℤ) : floorLaw s (c + z) = (floorLaw s c).map (· + z) := by
  rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ .of_discrete, toMeasure_floorLaw, toMeasure_floorLaw,
    Measure.map_map .of_discrete (by fun_prop)]
  simp only [add_right_comm c z, Int.floor_add_intCast, Function.comp_def]

/-- A coarser grid. -/
theorem floorLaw_map_ediv {N : ℕ} (hN : 0 < N) (s c : ℝ) :
    (floorLaw (N * s) (N * c)).map (· / (N : ℤ)) = floorLaw s c := by
  rw [← PMF.toMeasure_inj, ← PMF.toMeasure_map _ _ .of_discrete, toMeasure_floorLaw_mul, toMeasure_floorLaw,
    Measure.map_map .of_discrete (by fun_prop)]
  congr 1
  funext e
  have : (N : ℝ) ≠ 0 := by positivity
  simp only [Function.comp, ← mul_add, ← Int.floor_div_natCast, mul_div_cancel_left₀ _ this]

theorem real_floorLaw_le (hs : 0 < s) (c : ℝ) (z : ℤ) : (floorLaw s c).real z ≤ 1 / s := by
  rw [real_floorLaw]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ((realGaussian_le_volume hs _).trans_eq ?_)
  simp

/-- An event on which the Gaussian variable is large. -/
private theorem pr_floorLaw_le (hs : 0 < s) (ht : 0 ≤ t) {c : ℝ} {A : Set ℤ}
    (far : ∀ e z, z ∈ A → (z : ℝ) ≤ c + e → c + e < z + 1 → t * s ≤ |e|) :
    (floorLaw s c).prob A ≤ 2 * exp (-π * t ^ 2) :=
  (pr_floorLaw ..).trans_le ((measureReal_mono fun e he => far e _ he (Int.floor_le _) (Int.lt_floor_add_one _)).trans
    (realGaussian_abs_tail hs ht))

theorem floorLaw_tail (hs : 0 < s) (ht : 0 ≤ t) (c : ℝ) :
    (floorLaw s c).prob {z | t * s + 1 ≤ |z - c|} ≤ 2 * exp (-π * t ^ 2) :=
  pr_floorLaw_le hs ht fun _ _ (far : _ ≤ |_|) _ _ =>
    le_abs.2 ((le_abs.1 far).imp (fun _ => by linarith) fun _ => by linarith)

theorem floorLaw_half_tail (hs : 0 < s) (ht : 0 ≤ t) :
    (floorLaw s (1 / 2)).prob {z | t * s + 1 / 2 ≤ |(z : ℝ)|} ≤ 2 * exp (-π * t ^ 2) :=
  pr_floorLaw_le hs ht fun _ _ (far : _ ≤ |_|) _ _ =>
    le_abs.2 ((le_abs.1 far).imp (fun _ => by linarith) fun _ => by linarith)

theorem tv_floorLaw_le (hs : 0 < s) (le : s ≤ s') (c : ℝ) :
    (floorLaw s c).totalVariation (floorLaw s' c) ≤ s' / s - 1 := by
  rw [← PMF.tv_toMeasure, toMeasure_floorLaw, toMeasure_floorLaw]
  exact (Measure.tv_map_le _ _ (by fun_prop)).trans (tv_realGaussian_le hs le)

theorem tv_floorLaw_shift_le (hs : 0 < s) (c c' : ℝ) :
    (floorLaw s c).totalVariation (floorLaw s c') ≤ |c - c'| / s := by
  refine le_trans ?_ ((Measure.tv_map_le _ _ Int.measurable_floor).trans (tv_realGaussian_shift_le hs c c'))
  rw [← PMF.tv_toMeasure, toMeasure_floorLaw, toMeasure_floorLaw, Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

/-- The sum of two truncated Gaussians is close to a truncated Gaussian. -/
theorem tv_floorLaw_add_le (ht : 0 < t) (s c c' : ℝ) :
    ((floorLaw s c).bind fun z => (floorLaw t c').map (z + ·)).totalVariation (floorLaw √(s ^ 2 + t ^ 2) (c + c')) ≤
      1 / t := by
  have moved : Measurable fun x : ℝ => (realGaussian t).map (x + ·) := Measure.measurable_map_right _ measurable_add
  have cells (c : ℝ) (z : ℤ) : MeasurableSet ((fun e : ℝ => ⌊c + e⌋) ⁻¹' {z}) := fibers (by fun_prop) z
  have second (x) : discreteImage ((realGaussian t).map (x + ·)) (⌊c + c' + ·⌋) = floorLaw t (c + c' + x) := by
    simp only [discreteImage_map _ (measurable_const_add x) (cells _), floorLaw_eq, ← add_assoc]
  rw [floorLaw_eq s, bind_discreteImage (cells c), floorLaw_eq √_, ← realGaussian_conv, Measure.conv,
    Measure.map_prod_eq_bind _ _ measurable_add, discreteImage_bind _ moved (fun _ => inferInstance) (cells _)]
  refine PMF.tv_avg_avg_le _ (.of_fibers (cells c) fun z => (floorLaw t c').map (z + ·))
    (measurable_discreteImage moved (fun _ => inferInstance) (cells _)) (.of_forall fun x => ?_)
  have shift := tv_floorLaw_shift_le ht (c' + ⌊c + x⌋) (c + c' + x)
  rw [floorLaw_add_int] at shift
  simp only [second, add_comm ⌊c + x⌋]
  refine shift.trans (div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) ht.le) <;>
    linarith [Int.floor_le (c + x), Int.lt_floor_add_one (c + x)]

theorem pr_floorLaw_Iio (hs : 0 < s) (c : ℝ) (z : ℤ) :
    (floorLaw s c).prob (.Iio z) = Draw.cdf ((z - c) * s⁻¹) := by
  have _ := nullSingletonClass_realGaussian one_ne_zero
  conv_lhs => rw [← mul_one s, pr_floorLaw_mul]
  rw [Draw.cdf, gaussianMeasure_real, ← measureReal_congr Iio_ae_eq_Iic]
  congr 1 with e
  simp [Int.floor_lt, lt_mul_inv_iff₀' hs, lt_sub_iff_add_lt']

theorem real_floorLaw_eq (hs : 0 < s) (c : ℝ) (z : ℤ) :
    (floorLaw s c).real z = Draw.cdf ((z + 1 - c) * s⁻¹) - Draw.cdf ((z - c) * s⁻¹) := by
  simp only [PMF.real_eq_pr_Iio_sub, pr_floorLaw_Iio hs, Int.cast_add, Int.cast_one]

theorem mem_support_floorLaw (hs : 0 < s) (c : ℝ) (z : ℤ) : z ∈ (floorLaw s c).support := by
  rw [PMF.mem_support_iff_real, real_floorLaw, Ne, measureReal_eq_zero_iff]
  intro h
  simpa using ProbabilityTheory.gaussianReal_absolutelyContinuous' 0 (by simp; positivity) h

end QL.Common
