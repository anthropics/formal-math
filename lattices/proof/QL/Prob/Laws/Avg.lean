/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Prob.Measure.Meas
import QL.Prob.Distance.Mixture
import QL.Prob.Measure.Kernel
import QL.Prob.Measure.Pi
import QL.Prob.Pmf.Pi
public import QLStatement.Base.Math.Mixture
import QL.Prob.Measure.Bounded
public import PaperDetails.Common.Mixtures

/-! # A discrete sample whose law depends on a continuous sample -/

public section

open MeasureTheory

namespace PMF

variable {X X' α β : Type} [MeasurableSpace X] [MeasurableSpace X']

variable [Countable α] [Nonempty α] (ν : Measure X) [IsProbabilityMeasure ν]
  {K K' : X → PMF α}

theorem avg_apply (h : Meas K) (a : α) : avg ν K a = ∫⁻ x, K x a ∂ν := by
  have total : HasSum (fun a => ∫⁻ x, K x a ∂ν) 1 := by
    simp [ENNReal.summable.hasSum_iff, ← lintegral_tsum fun a => (h a).aemeasurable]
  exact congrArg (fun μ : PMF α => μ a) (dite_eq_left total)

theorem pr_avg (h : Meas K) (A : Set α) : (avg ν K).prob A = ∫ x, (K x).prob A ∂ν := by
  simp only [prob]
  rw [integral_toReal (h.outer A).aemeasurable (ae_of_all _ fun x => ((K x).toOuterMeasure_ne_top A).lt_top)]
  simp only [toOuterMeasure_apply]
  rw [lintegral_tsum fun a => by by_cases ha : a ∈ A <;> simp [ha, (h a).aemeasurable]]
  exact congrArg _ (tsum_congr fun a => by by_cases ha : a ∈ A <;> simp [ha, avg_apply ν h])

theorem toMeasure_avg [MeasurableSpace α] [MeasurableSingletonClass α] (h : Meas K) :
    (avg ν K).toMeasure = ν.bind fun x => (K x).toMeasure :=
  Measure.ext_of_singleton fun a => by
    simp only [Measure.bind_apply (.singleton a) h.toMeasure.aemeasurable, toMeasure_apply_singleton _ _ (.singleton a),
      avg_apply ν h]

theorem avg_bind [Countable β] [Nonempty β] (h : Meas K) (f : α → PMF β) :
    (avg ν K).bind f = avg ν fun x => (K x).bind f := by
  ext b
  rw [avg_apply ν (h.bind fun a => .const (f a))]
  simp only [bind_apply, avg_apply ν h]
  rw [lintegral_tsum fun a => ((h a).mul_const _).aemeasurable]
  exact tsum_congr fun a => (lintegral_mul_const _ (h a)).symm

theorem avg_map_measure {f : X' → X} (ν : Measure X') [IsProbabilityMeasure ν] (hf : Measurable f) (h : Meas K) :
    avg (ν.map f) K = avg ν fun x => K (f x) := by
  ext a
  rw [avg_apply _ h, avg_apply _ (h.comp hf), lintegral_map (h a) hf]

theorem tv_avg_avg_le_integral (h : Meas K) (h' : Meas K') :
    (avg ν K).totalVariation (avg ν K') ≤ ∫ x, (K x).totalVariation (K' x) ∂ν := by
  let : MeasurableSpace α := ⊤
  simpa only [← toMeasure_avg _ h, ← toMeasure_avg _ h', tv_toMeasure] using
    ν.tv_bind_bind_le_integral h.toMeasure h'.toMeasure
      (.of_bound (h.tv h').aestronglyMeasurable 1 (ae_of_all _ fun x => abs_tv_le_one ..))
      (ae_of_all _ fun x => (tv_toMeasure ..).le)

omit [Countable α] [Nonempty α] in
theorem integral_tv_le {ε : ℝ} (le : ∀ᵐ x ∂ν, (K x).totalVariation (K' x) ≤ ε) :
    ∫ x, (K x).totalVariation (K' x) ∂ν ≤ ε := by
  simpa using integral_mono_of_nonneg (ae_of_all _ fun x => tv_nonneg ..) (integrable_const ε) le

theorem tv_avg_avg_le (h : Meas K) (h' : Meas K') {ε : ℝ} (le : ∀ᵐ x ∂ν, (K x).totalVariation (K' x) ≤ ε) :
    (avg ν K).totalVariation (avg ν K') ≤ ε :=
  (tv_avg_avg_le_integral ν h h').trans (integral_tv_le ν le)

theorem Meas.avg_left {M : X' → Measure X} (hM : Measurable M) [∀ x, IsProbabilityMeasure (M x)] (h : Meas K) :
    Meas fun x => PMF.avg (M x) K := fun a => by
  simp only [avg_apply _ h]
  exact (Measure.measurable_lintegral (h a)).comp hM

theorem avg_bind_measure (ν : Measure X') [IsProbabilityMeasure ν] {M : X' → Measure X} (hM : Measurable M)
    [∀ x, IsProbabilityMeasure (M x)] (h : Meas K) : avg (ν.bind M) K = avg ν fun x => avg (M x) K := by
  have := Measure.isProbabilityMeasure_bind_of_measurable (μ := ν) hM
  ext a
  rw [avg_apply _ h, avg_apply _ (h.avg_left hM), Measure.lintegral_bind hM.aemeasurable (h a).aemeasurable]
  simp only [avg_apply _ h]

end PMF
