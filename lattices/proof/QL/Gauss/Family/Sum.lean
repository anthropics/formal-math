/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Family.Integral
public import QL.Gauss.Sum.Basic
import QL.Analysis.Measure.Count
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Gaussian sums as smooth functions of the form and the center: integrals for the counting measure -/

public section

namespace QL

open MeasureTheory Real Filter Topology ContinuousLinearMap
open scoped InnerProductSpace ContDiff

variable {V X E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ∞} {e k m : X → V → ℝ} {x₀ : X}

variable {ι : Type} {w : ι → V} {g : V → E} [FiniteDimensional ℝ E]

omit [NormedSpace ℝ V] in
private theorem GaussPoints.countable (hw : GaussPoints w) : Countable ι := by
  simpa [Set.countable_univ_iff, Function.support_eq_univ fun i => (gaussianWeight_pos 1 (w i)).ne'] using
    (hw 1 one_pos).countable_support

omit [NormedSpace ℝ V] in
private theorem GaussPoints.tsum_eq [MeasurableSpace ι] [MeasurableSingletonClass ι] (hw : GaussPoints w) (g : ι → E) :
    ∑' i, g i = ∫ i, g i ∂.count := by
  have := hw.countable
  exact tsum_eq_integral_count g

omit [NormedSpace ℝ V] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem GaussPoints.count [MeasurableSpace ι] [DiscreteMeasurableSpace ι] (hw : GaussPoints w) (hg : Mild g) :
    GaussFinite .count w ∧ MildAlong .count w fun i => g (w i) :=
  have := hw.countable
  ⟨⟨StronglyMeasurable.of_discrete.aestronglyMeasurable, fun s hs => integrable_count_iff.2 (hw s hs).norm⟩,
    StronglyMeasurable.of_discrete.aestronglyMeasurable, _, hg.norm, fun _ => le_rfl⟩

omit [NormedSpace ℝ V] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem Coercive.summable {b : V → ℝ} (hb : Coercive b) (hw : GaussPoints w) (hg : Mild g) :
    Summable fun i => exp (-π * b (w i)) * ‖g (w i)‖ := by
  let : MeasurableSpace ι := ⊤
  have := hw.countable
  obtain ⟨δ, hδ, C, le⟩ := hb
  obtain ⟨_, bound, le⟩ :=
    (hw.count hg).1.exists_bound (l := pure ()) (e := fun _ => b) ⟨δ, hδ, C, le⟩ (hw.count hg).2.le
  exact .of_nonneg_of_le (fun _ => by positivity) le (integrable_count_iff.1 bound).of_norm

omit [NormedSpace ℝ V] in
theorem Coercive.gaussSummable {b : V → ℝ} (hb : Coercive b) (hw : GaussPoints w) : GaussSummable fun i => b (w i) := by
  simpa only [norm_one, mul_one] using! hb.summable hw (.const (1 : ℝ))

omit [NormedSpace ℝ V] in
theorem Coercive.hasEx [Nonempty ι] {b g : V → ℝ} (hb : Coercive b) (hw : GaussPoints w) (hg : Mild g) :
    (gaussianLaw fun i => b (w i)).HasEx fun i => g (w i) := by
  have weighted : Summable fun i => exp (-π * b (w i)) * g (w i) :=
    .of_norm_bounded (hb.summable hw hg) fun i => by rw [norm_mul, norm_of_nonneg (exp_pos _).le]
  exact (weighted.div_const _).congr fun i => by rw [gaussianLaw_real (hb.gaussSummable hw), div_mul_eq_mul_div]

namespace GaussFamily

section
variable (he : GaussFamily n e x₀) (hw : GaussPoints w) (hg : Mild g)
include he hw hg

theorem contDiffAt_tsum_cos (hm : IsQuadratic n m x₀) (θ : ℝ) :
    ContDiffAt ℝ n (fun x => ∑' i, (exp (-π * e x (w i)) * cos (m x (w i) + θ)) • g (w i)) x₀ := by
  let : MeasurableSpace ι := ⊤
  simpa only [hw.tsum_eq] using he.contDiffAt_integral_cos (hw.count hg).1 (hw.count hg).2 hm θ

theorem contDiffAt_tsum : ContDiffAt ℝ n (fun x => ∑' i, exp (-π * e x (w i)) • g (w i)) x₀ := by
  simpa using he.contDiffAt_tsum_cos hw hg (.const (r := fun _ => 0) contDiffAt_const) 0

omit hg in
theorem continuousAt_tsum {g : X → ι → E} (cont : ∀ i, ContinuousAt (g · i) x₀)
    (le : MildNear (𝓝 x₀) w g) :
    ContinuousAt (fun x => ∑' i, exp (-π * e x (w i)) • g x i) x₀ := by
  let : MeasurableSpace ι := ⊤
  have := hw.countable
  simpa only [hw.tsum_eq] using he.continuousAt_integral (hw.count (.const (1 : ℝ))).1
    (fun _ => StronglyMeasurable.of_discrete.aestronglyMeasurable) cont le

omit hg in
theorem eventually_gaussSummable : ∀ᶠ x in 𝓝 x₀, GaussSummable fun i => e x (w i) :=
  he.eventually_grows.eventually.mono fun _ hx => hx.gaussSummable hw

omit hg in
theorem contDiffAt_gaussianSum : ContDiffAt ℝ n (fun x => gaussianSum fun i => e x (w i)) x₀ := by
  simpa only [smul_eq_mul, mul_one] using! he.contDiffAt_tsum hw (.const (1 : ℝ))

end

section
variable [FiniteDimensional ℝ X] (he : GaussFamily 1 e x₀) (hw : GaussPoints w) (hg : Mild g) {e' m' : V → X →L[ℝ] ℝ}
  (he' : ∀ y, HasFDerivAt (e · y) (e' y) x₀)
include he hw hg he'

theorem hasFDerivAt_tsum_cos (hm : IsQuadratic 1 m x₀) (θ : ℝ) (hm' : ∀ y, HasFDerivAt (m · y) (m' y) x₀) :
    HasFDerivAt (fun x => ∑' i, (exp (-π * e x (w i)) * cos (m x (w i) + θ)) • g (w i))
      (∑' i, exp (-π * e x₀ (w i)) •
        (-(π * cos (m x₀ (w i) + θ)) • e' (w i) - sin (m x₀ (w i) + θ) • m' (w i)).smulRight (g (w i))) x₀ := by
  let : MeasurableSpace ι := ⊤
  have := FiniteDimensional.complete ℝ E
  simpa only [hw.tsum_eq] using he.hasFDerivAt_integral_cos (hw.count hg).1 (hw.count hg).2 hm θ he' hm'

end

section Line
variable {e k : ℝ → V → ℝ} {e' k' : V → ℝ} {t : ℝ} (he : GaussFamily 1 e t) (hw : GaussPoints w)
  (he' : ∀ y, HasDerivAt (e · y) (e' y) t)
include he hw he'

theorem hasDerivAt_tsum (hg : Mild g) : HasDerivAt (fun t => ∑' i, exp (-π * e t (w i)) • g (w i))
    (-π • ∑' i, exp (-π * e t (w i)) • e' (w i) • g (w i)) t := by
  let : MeasurableSpace ι := ⊤
  have := FiniteDimensional.complete ℝ E
  simpa only [hw.tsum_eq] using he.hasDerivAt_integral (hw.count hg).1 (hw.count hg).2 he'

theorem hasDerivAt_gaussianSum : HasDerivAt (fun t => gaussianSum fun i => e t (w i))
    (-π * ∑' i, exp (-π * e t (w i)) * e' (w i)) t := by
  simpa only [smul_eq_mul, mul_one] using! he.hasDerivAt_tsum hw he' (.const (1 : ℝ))

theorem hasDerivAt_tsum_mul (hg : Mild g) (hk : IsQuadratic 1 k t) (hk' : ∀ y, HasDerivAt (k · y) (k' y) t) :
    HasDerivAt (fun t => ∑' i, exp (-π * e t (w i)) • k t (w i) • g (w i))
      (∑' i, exp (-π * e t (w i)) • k' (w i) • g (w i) -
        π • ∑' i, exp (-π * e t (w i)) • e' (w i) • k t (w i) • g (w i)) t := by
  let : MeasurableSpace ι := ⊤
  have := FiniteDimensional.complete ℝ E
  simpa only [hw.tsum_eq] using he.hasDerivAt_integral_mul (hw.count hg).1 (hw.count hg).2 he' hk hk'

theorem hasDerivAt_tsum_cos (hg : Mild g) {m : ℝ → V → ℝ} {m' : V → ℝ} (hm : IsQuadratic 1 m t) (θ : ℝ)
    (hm' : ∀ y, HasDerivAt (m · y) (m' y) t) :
    HasDerivAt (fun t => ∑' i, (exp (-π * e t (w i)) * cos (m t (w i) + θ)) • g (w i))
      (∑' i, exp (-π * e t (w i)) •
        (-(π * cos (m t (w i) + θ)) * e' (w i) - sin (m t (w i) + θ) * m' (w i)) • g (w i)) t := by
  refine (he.hasFDerivAt_tsum_cos hw hg (fun y => (he' y).hasFDerivAt) hm θ
    fun y => (hm' y).hasFDerivAt).hasDerivAt.congr_deriv ?_
  refine ((toSpanSingletonLIE ℝ E).symm.toContinuousLinearEquiv.map_tsum).trans (tsum_congr fun i => ?_)
  simp

variable [Nonempty ι]

theorem hasDerivAt_log_gaussianSum : HasDerivAt (fun t => log (gaussianSum fun i => e t (w i)))
    (-π * (gaussianLaw fun i => e t (w i)).expectation fun i => e' (w i)) t := by
  have summable := (he.eventually_gaussSummable hw).self_of_nhds
  exact ((he.hasDerivAt_gaussianSum hw he').log (gaussianSum_pos summable).ne').congr_deriv
    (by rw [ex_gaussianLaw summable, mul_div_assoc])

/-- The derivative of a mean is the mean of the derivative and a covariance. -/
theorem hasDerivAt_ex {g : V → ℝ} (hg : Mild g) (hk : IsQuadratic 1 k t) (hk' : ∀ y, HasDerivAt (k · y) (k' y) t) :
    HasDerivAt (fun t => (gaussianLaw fun i => e t (w i)).expectation fun i => k t (w i) * g (w i))
      (((gaussianLaw fun i => e t (w i)).expectation fun i => k' (w i) * g (w i)) -
        π * (((gaussianLaw fun i => e t (w i)).expectation fun i => e' (w i) * (k t (w i) * g (w i))) -
          ((gaussianLaw fun i => e t (w i)).expectation fun i => e' (w i)) *
            (gaussianLaw fun i => e t (w i)).expectation fun i => k t (w i) * g (w i))) t := by
  have near := he.eventually_gaussSummable hw
  have mass := he.hasDerivAt_gaussianSum hw he'
  have pos := (gaussianSum_pos near.self_of_nhds).ne'
  refine (((he.hasDerivAt_tsum_mul hw he' hg hk hk').div mass pos).congr_of_eventuallyEq
    (near.mono fun x hx => ex_gaussianLaw hx _)).congr_deriv ?_
  simp only [ex_gaussianLaw near.self_of_nhds, smul_eq_mul]
  field

end Line

variable [Nonempty ι] (he : GaussFamily n e x₀) (hw : GaussPoints w)
include he hw

theorem continuousAt_ex {g : X → ι → ℝ} (cont : ∀ i, ContinuousAt (g · i) x₀)
    (le : MildNear (𝓝 x₀) w g) :
    ContinuousAt (fun x => (gaussianLaw fun i => e x (w i)).expectation (g x)) x₀ := by
  have near := he.eventually_gaussSummable hw
  have mass := (he.contDiffAt_gaussianSum hw).continuousAt
  exact ((he.continuousAt_tsum hw cont le).div mass (gaussianSum_pos near.self_of_nhds).ne').congr
    (near.mono fun x hx => (ex_gaussianLaw hx _).symm)

end GaussFamily

end QL
