/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Family.Integral

/-! # Gaussian distributions on a closed subgroup that depend on a real parameter: the derivative of a mean -/

public section

namespace QL

open InnerProductSpace Real MeasureTheory Topology
open scoped ENNReal

variable {V V' G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V']
  [InnerProductSpace ℝ V'] [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [MeasurableSpace G]
  [BorelSpace G] {φ : G →+ V} (hφ : IsClosedEmbedding φ) (m : Measure G) [m.IsAddHaarMeasure]

include hφ in
/-- Gaussian functions are integrable on a closed subgroup. -/
theorem gaussFinite_haar : GaussFinite m φ := by
  borelize V
  have := hφ.locallyCompactSpace
  have := hφ.isEmbedding.secondCountableTopology
  have := hφ.continuous
  refine ⟨by fun_prop, fun s hs => ⟨by fun_prop, ?_⟩⟩
  let g (v : V) : ℝ≥0∞ := ‖exp (π / s ^ 2) * gaussianWeight (√2 * s) v‖ₑ
  have hg : Measurable g := by fun_prop
  have fin : ∫⁻ v, g v < ⊤ := ((integrable_gaussianWeight (show 0 < √2 * s by positivity)).const_mul _).2
  let K : Set G := φ ⁻¹' Metric.closedBall (0 : V) 2
  have hK : m K < ⊤ := (hφ.isCompact_preimage (isCompact_closedBall 0 2)).measure_lt_top
  have hS : MeasurableSet {p : G × V | dist p.2 (φ p.1) ≤ 1} :=
    (isClosed_le (by fun_prop) continuous_const).measurableSet
  have ball (y : G) : volume (Metric.closedBall (0 : V) 1) * ‖gaussianWeight s (φ y)‖ₑ ≤
      ∫⁻ v, {p : G × V | dist p.2 (φ p.1) ≤ 1}.indicator (fun p => g p.2) (y, v) := by
    rw [← Measure.addHaar_closedBall_center volume (φ y), mul_comm,
      ← lintegral_indicator_const measurableSet_closedBall]
    refine lintegral_mono fun v => Set.indicator_apply_le' (fun hv => ?_) fun _ => zero_le
    rw [Set.indicator_of_mem (by exact hv)]
    refine enorm_le_iff_norm_le.2 ?_
    rw [norm_of_nonneg (gaussianWeight_pos ..).le, norm_of_nonneg (mul_pos (exp_pos _) (gaussianWeight_pos ..)).le,
      gaussianWeight, gaussianWeight, ← exp_add, exp_le_exp, mul_pow, sq_sqrt two_pos.le]
    have near : ‖v‖ ≤ ‖φ y‖ + 1 := norm_le_of_mem_closedBall hv
    have near_sq : ‖v‖ ^ 2 ≤ 2 * (‖φ y‖ ^ 2 + 1 ^ 2) := (pow_le_pow_left₀ (norm_nonneg _) near 2).trans (add_sq_le ..)
    field_simp
    linarith
  have fiber (v : V) : ∫⁻ y, {p : G × V | dist p.2 (φ p.1) ≤ 1}.indicator (fun p => g p.2) (y, v) ∂m ≤ g v * m K := by
    refine (lintegral_indicator_const_le {y : G | dist v (φ y) ≤ 1} (g v)).trans (mul_le_mul_right ?_ _)
    rcases {y : G | dist v (φ y) ≤ 1}.eq_empty_or_nonempty with e | ⟨y₀, h₀⟩
    · simp [e]
    · rw [← measure_preimage_add m (-y₀) K]
      refine measure_mono fun y (hy : dist v (φ y) ≤ 1) => mem_closedBall_zero_iff.2 ?_
      rw [map_add, map_neg, neg_add_eq_sub, ← dist_eq_norm]
      linarith [dist_triangle_left (φ y) (φ y₀) v, show dist v (φ y₀) ≤ 1 from h₀]
  have := (lintegral_mono ball (μ := m)).trans ((lintegral_lintegral_swap (f := fun (y : G) v =>
    {p : G × V | dist p.2 (φ p.1) ≤ 1}.indicator (fun p => g p.2) (y, v))
      ((hg.comp measurable_snd).indicator hS).aemeasurable).le.trans (lintegral_mono fiber))
  rw [lintegral_const_mul' _ _ measure_closedBall_lt_top.ne, lintegral_mul_const _ hg] at this
  exact ENNReal.lt_top_of_mul_ne_top_right (this.trans_lt (ENNReal.mul_lt_top fin hK)).ne
    (Metric.measure_closedBall_pos volume 0 one_pos).ne'

/-- P02 Lemma 5.7, general form (as printed: `P02.contDiff_mean`): `t` lies in an open set `U`, and `φ` identifies the
group with a closed subgroup; `μ t` is the distribution of `y`, whose density is proportional to `ρ(x)`, and `M'` is
`Ṁ`. Here `τ = 2π ⟨x, Ṁ M⁻¹ (x + c)⟩ = 2π ⟨M y - c, Ṁ y⟩`. -/
theorem hasDerivAt_tilted_haar (hφ : IsClosedEmbedding φ) (m : Measure G) [m.IsAddHaarMeasure] [FiniteDimensional ℝ V']
    {Φ : G → ℝ} (hΦ : Measurable Φ) (h01 : ∀ y, Φ y ∈ Set.Icc 0 1) (c : V') {M M' : ℝ → V →L[ℝ] V'} {U : Set ℝ}
    (hU : IsOpen U) (hM : ∀ t ∈ U, HasDerivAt M (M' t) t) (hM' : ContinuousOn M' U)
    (bij : ∀ t ∈ U, Function.Bijective (M t)) :
    let τ (t : ℝ) (y : G) : ℝ := 2 * π * ⟪M t (φ y) - c, M' t (φ y)⟫_ℝ
    let μ (t : ℝ) : Measure G := m.tilted fun y => -π * ‖M t (φ y) - c‖ ^ 2
    let F (t : ℝ) : ℝ := ∫ y, Φ y ∂μ t
    let F' (t : ℝ) : ℝ := F t * ∫ y, τ t y ∂μ t - ∫ y, Φ y * τ t y ∂μ t
    (∀ t ∈ U, IsProbabilityMeasure (μ t) ∧ Integrable (τ t) (μ t) ∧ HasDerivAt F (F' t) t) ∧ ContinuousOn F' U := by
  intro τ μ F F'
  have finite := gaussFinite_haar hφ m
  have bounded : MildAlong m φ Φ :=
    ⟨hΦ.aestronglyMeasurable, _, .const 1, fun y => (norm_of_nonneg (h01 y).1).trans_le (h01 y).2⟩
  have smooth : ContDiffOn ℝ 1 M U := (contDiffOn_succ_iff_deriv_of_isOpen (n := 0) hU).2
    ⟨fun t ht => (hM t ht).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 (hM'.congr fun t ht => (hM t ht).deriv)⟩
  have family t (ht : t ∈ U) : GaussFamily 1 (fun t y => ‖M t y - c‖ ^ 2) t := by
    simpa only [sub_eq_add_neg] using
      GaussFamily.normSq (smooth.contDiffAt (hU.mem_nhds ht)) contDiffAt_const (bij t ht).1
  have deriv t (ht : t ∈ U) : HasDerivAt F (F' t) t := by
    refine ((family t ht).hasDerivAt_integral_tilted finite bounded fun y =>
      (((hM t ht).clm_apply (hasDerivAt_const t y)).sub_const c).norm_sq).congr_deriv ?_
    simp only [F', F, τ, μ, map_zero, add_zero, smul_eq_mul, mul_comm (Φ _), mul_assoc, integral_const_mul]
    ring
  refine ⟨fun t ht => ?_, (ContDiffOn.continuousOn_deriv_of_isOpen (fun t ht =>
    ((family t ht).contDiffAt_integral_tilted finite bounded).contDiffWithinAt) hU le_rfl).congr
      fun t ht => (deriv t ht).deriv.symm⟩
  have mass := (family t ht).integrable_mass finite
  have := hφ.continuous
  exact ⟨isProbabilityMeasure_tilted mass, (integrable_tilted_iff mass _).2 ((family t ht).integrable finite
    (.of_mild (g := fun y => 2 * π * ⟪M t y - c, M' t y⟫_ℝ) (by fun_prop) (by fun_prop))), deriv t ht⟩

end QL
