/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.Gauss.Continuous.Norm
import QL.Num.Real.Error
import QL.Analysis.Measure.Integrable
import QL.Gauss.Continuous.Stein
import Mathlib.Probability.Distributions.Gaussian.Fernique
import QL.Analysis.Calculus.LogSumExp
import QL.Analysis.Calculus.Interval
import QL.Num.Field.Inequality

/-! # Gordon's comparison theorem for Gaussian processes

[DS01, Lemma II.9] by interpolation: the iterated maximum is smoothed, and by Gaussian integration by parts
the mean of the smooth form is monotone along the path `sin θ • x + cos θ • y` from `y` to `x`. -/

public section

namespace QL

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped RealInnerProductSpace

/-! ## Gaussian processes indexed by pairs -/

variable {U V E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gaussian process `⟪x u v, g⟫` at the point `g`. -/
private noncomputable def process (x : U → V → E) (g : E) (u : U) (v : V) : ℝ := ⟪x u v, g⟫

@[fun_prop] private theorem continuous_process (x : U → V → E) : Continuous (process x) := by
  unfold process
  fun_prop

variable [Fintype U] [Fintype V]

private theorem abs_process_le (x : U → V → E) (g : E) (u : U) (v : V) : |process x g u v| ≤ ‖x‖ * ‖g‖ := by
  grw [process, abs_real_inner_le_norm, norm_le_pi_norm (x u) v, norm_le_pi_norm x u]

private theorem abs_process_blend_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (x y : U → V → E) (g : E) (u : U)
    (v : V) : |process (a • x + b • y) g u v| ≤ (‖x‖ + ‖y‖) * ‖g‖ := by
  grw [abs_process_le, norm_add_le, norm_smul, norm_smul, norm_eq_abs, norm_eq_abs, ha, hb, one_mul, one_mul]

/-! ## The smooth form of `max_u ε max_v z u v` and its first two derivatives -/

variable (ε : ℝ)

/-- The inner maxima, smoothed and multiplied by `ε`. -/
private noncomputable def innerMax (z : U → V → ℝ) (u : U) : ℝ := ε * logSumExp (z u)

/-- The smooth form of `max_u ε max_v z u v`. -/
private noncomputable def smoothMax (z : U → V → ℝ) : ℝ := logSumExp (innerMax ε z)

/-- A probability vector on pairs; `ε * weight ε z` is the gradient of `smoothMax ε` at `z`. -/
private noncomputable def weight (z : U → V → ℝ) (u : U) (v : V) : ℝ := softmax (innerMax ε z) u * softmax (z u) v

/-- The mean of `d` for the probability vector `weight ε z`. -/
private noncomputable def weightMean (z d : U → V → ℝ) : ℝ := softMean (innerMax ε z) fun u => softMean (z u) (d u)

/-- The logarithmic derivative of `weight ε · u v` at `z` in the direction `d`. -/
private noncomputable def logSlope (z d : U → V → ℝ) (u : U) (v : V) : ℝ :=
  d u v + (ε - 1) * softMean (z u) (d u) - ε * weightMean ε z d

private theorem weightMean_eq_sum (z d : U → V → ℝ) : weightMean ε z d = ∑ u, ∑ v, weight ε z u v * d u v := by
  simp only [weightMean, weight, softMean_apply, Finset.mul_sum, mul_assoc]

variable [Nonempty U] [Nonempty V]

section
variable {z d : U → V → ℝ} {M : ℝ}

private theorem abs_weight_le_one (z : U → V → ℝ) (u : U) (v : V) : |weight ε z u v| ≤ 1 := by
  rw [weight, abs_of_nonneg (mul_nonneg (softmax_nonneg ..) (softmax_nonneg ..))]
  exact (mul_le_of_le_one_left (softmax_nonneg ..) (softmax_le_one ..)).trans (softmax_le_one ..)

private theorem abs_smoothMax_le (h : ∀ u v, |z u v| ≤ M) :
    |smoothMax ε z| ≤ |ε| * (M + log (Fintype.card V)) + log (Fintype.card U) := by
  refine abs_logSumExp_le fun u => ?_
  grw [innerMax, abs_mul, abs_logSumExp_le (h u)]

private theorem abs_weightMean_le (h : ∀ u v, |d u v| ≤ M) : |weightMean ε z d| ≤ M :=
  abs_softMean_le fun u => abs_softMean_le (h u)

private theorem abs_logSlope_le (h : ∀ u v, |d u v| ≤ M) (u : U) (v : V) :
    |logSlope ε z d u v| ≤ M + |ε - 1| * M + |ε| * M := by
  grw [logSlope, abs_sub, abs_add_le, abs_mul, abs_mul, h, abs_softMean_le (h u), abs_weightMean_le ε h]

/-- For a large factor `β` the smooth form is the iterated maximum, up to an error that is free of `β`. -/
private theorem abs_smoothMax_sub_le (hε : |ε| = 1) (z : U → V → ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    |smoothMax ε (fun u v => β * z u v) - β * ⨆ u, ε * ⨆ v, z u v| ≤ log (Fintype.card V) + log (Fintype.card U) := by
  refine abs_logSumExp_sub_le hβ fun u => ?_
  rw [innerMax, mul_left_comm, ← mul_sub, abs_mul, hε, one_mul]
  simpa using abs_logSumExp_sub_le (f := fun v => β * z u v) (a := z u) (M := 0) hβ (by simp)

/-- The terms `n u v + n u' v'` of a direction cancel in the mean; `k` vanishes within a row. -/
private theorem weightMean_logSlope (z n : U → V → ℝ) {k : U → V → U → V → ℝ} (hk : ∀ u v v', k u v u v' = 0) :
    weightMean ε z (fun u v => logSlope ε z (fun u' v' => n u v + n u' v' + k u v u' v') u v) =
      -ε * weightMean ε z fun u v => weightMean ε z (k u v) := by
  simp only [logSlope, weightMean, hk, ← smul_eq_mul, ← Pi.add_def, ← Pi.sub_def, ← Pi.smul_def, map_add, map_sub,
    map_smul, softMean_const]
  module

variable {γ : ℝ → U → V → ℝ} {s : ℝ} (h : ∀ u v, HasDerivAt (γ · u v) (d u v) s)
include h

private theorem hasDerivAt_smoothMax :
    HasDerivAt (fun s => smoothMax ε (γ s)) (ε * weightMean ε (γ s) d) s := by
  rw [weightMean, ← smul_eq_mul, ← map_smul]
  exact hasDerivAt_logSumExp fun u => (hasDerivAt_logSumExp (h u)).const_mul ε

private theorem hasDerivAt_weight (u : U) (v : V) :
    HasDerivAt (fun s => weight ε (γ s) u v) (weight ε (γ s) u v * logSlope ε (γ s) d u v) s := by
  have outer := hasDerivAt_softmax (γ := fun s => innerMax ε (γ s))
    (fun u' => (hasDerivAt_logSumExp (h u')).const_mul ε) u
  refine (outer.fun_mul (hasDerivAt_softmax (h u) v)).congr_deriv ?_
  simp only [weight, logSlope, weightMean, ← smul_eq_mul ε, ← Pi.smul_def, map_smul]
  simp only [smul_eq_mul]
  ring

end

/-! ## Interpolation between two Gaussian processes -/

private theorem continuous_weight (x : U → V → E) (u : U) (v : V) :
    Continuous fun g => weight ε (process x g) u v := by
  unfold weight innerMax
  fun_prop

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem integrable_smoothMax (x : U → V → E) :
    Integrable (fun g => smoothMax ε (process x g)) (stdGaussian E) := by
  have bound : Integrable (fun g : E => |ε| * (‖x‖ * ‖g‖ + log (Fintype.card V)) + log (Fintype.card U))
      (stdGaussian E) :=
    (((IsGaussian.integrable_fun_id.norm.const_mul _).add (integrable_const _)).const_mul _).add (integrable_const _)
  refine bound.mono' (Continuous.aestronglyMeasurable ?_) (.of_forall fun g => abs_smoothMax_le ε (abs_process_le x g))
  unfold smoothMax innerMax
  fun_prop

private theorem integrable_weight_mul (x : U → V → E) (u : U) (v : V) {f : E → ℝ}
    (hf : Integrable f (stdGaussian E)) : Integrable (fun g => weight ε (process x g) u v * f g) (stdGaussian E) :=
  hf.bdd_mul (continuous_weight ε x u v).aestronglyMeasurable (.of_forall fun _ => abs_weight_le_one ..)

private theorem integrable_logSlope (x : U → V → E) (w : E) (u : U) (v : V) :
    Integrable (fun g => logSlope ε (process x g) (process x w) u v) (stdGaussian E) := by
  refine .of_bound (Continuous.aestronglyMeasurable ?_) _
    (.of_forall fun g => abs_logSlope_le ε (abs_process_le x w) u v)
  unfold logSlope weightMean innerMax
  fun_prop

private theorem integral_weightMean (x : U → V → E) {D : E → U → V → ℝ}
    (hD : ∀ u v, Integrable (D · u v) (stdGaussian E)) :
    ∫ g, weightMean ε (process x g) (D g) ∂stdGaussian E =
      ∑ u, ∑ v, ∫ g, weight ε (process x g) u v * D g u v ∂stdGaussian E := by
  have summand (u v) := integrable_weight_mul ε x u v (hD u v)
  simp only [weightMean_eq_sum]
  rw [integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => summand u v]
  simp only [integral_finsetSum _ fun v _ => summand _ v]

/-- Gaussian integration by parts in each term of the mean. -/
private theorem integral_weightMean_process (x y : U → V → E) :
    ∫ g, weightMean ε (process x g) (process y g) ∂stdGaussian E =
      ∫ g, weightMean ε (process x g) (fun u v => logSlope ε (process x g) (process x (y u v)) u v)
        ∂stdGaussian E := by
  rw [integral_weightMean ε x (D := process y) fun u v => IsGaussian.integrable_id.const_inner (y u v),
    integral_weightMean ε x fun u v => integrable_logSlope ε x (y u v) u v]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  refine stein_stdGaussian (fun g => ?_) (continuous_weight ε x u v) (.of_bound fun _ => abs_weight_le_one ..)
    (integrable_weight_mul ε x u v (integrable_logSlope ε x (y u v) u v))
  have along_line (u' v') : HasDerivAt (fun s : ℝ => process x (g + s • y u v) u' v') (process x (y u v) u' v') 0 := by
    simpa only [process, inner_add_right, real_inner_smul_right, one_mul, id] using
      ((hasDerivAt_id (0 : ℝ)).mul_const ⟪x u' v', y u v⟫).const_add ⟪x u' v', g⟫
  simpa only [zero_smul, add_zero] using! hasDerivAt_weight ε along_line u v

private theorem hasDerivAt_integral_smoothMax (x y : U → V → E) (θ : ℝ) :
    HasDerivAt (fun θ => ∫ g, smoothMax ε (process (sin θ • x + cos θ • y) g) ∂stdGaussian E)
      (∫ g, ε * weightMean ε (process (sin θ • x + cos θ • y) g) (process (cos θ • x + -sin θ • y) g)
        ∂stdGaussian E) θ := by
  have integrable (θ : ℝ) := integrable_smoothMax ε (sin θ • x + cos θ • y)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun g => |ε| * ((‖x‖ + ‖y‖) * ‖g‖))
    (F' := fun θ g => ε * weightMean ε (process (sin θ • x + cos θ • y) g) (process (cos θ • x + -sin θ • y) g))
    univ_mem (.of_forall fun θ => (integrable θ).1) (integrable θ)
    (Continuous.aestronglyMeasurable ?_) (.of_forall fun g θ _ => ?_)
    ((IsGaussian.integrable_fun_id.norm.const_mul _).const_mul _)
    (.of_forall fun g θ _ => hasDerivAt_smoothMax ε fun u v => ?_)).2
  · unfold weightMean innerMax
    fun_prop
  · have abs_neg_sin_le : |-sin θ| ≤ 1 := (abs_neg _).trans_le (abs_sin_le_one θ)
    grw [norm_eq_abs, abs_mul, abs_weightMean_le ε (abs_process_blend_le (abs_cos_le_one θ) abs_neg_sin_le x y g)]
  · simp only [process, Pi.add_apply, Pi.smul_apply, inner_add_left, real_inner_smul_left]
    exact ((hasDerivAt_sin θ).mul_const _).fun_add ((hasDerivAt_cos θ).mul_const _)

private theorem abs_integral_smoothMax_sub_le (hε : |ε| = 1) (x : U → V → E) {β : ℝ} (hβ : 0 ≤ β) :
    |∫ g, smoothMax ε (process (β • x) g) ∂stdGaussian E - β * ∫ g, ⨆ u, ε * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian E| ≤
      log (Fintype.card V) + log (Fintype.card U) := by
  have integrable_max : Integrable (fun g => ⨆ u, ε * ⨆ v, ⟪x u v, g⟫) (stdGaussian E) :=
    integrable_iSup fun u => (integrable_iSup fun v => IsGaussian.integrable_id.const_inner _).const_mul ε
  have process_smul (g) : process (β • x) g = fun u v => β * ⟪x u v, g⟫ := by
    ext u v
    exact real_inner_smul_left ..
  rw [← integral_const_mul, ← integral_sub (integrable_smoothMax ε _) (integrable_max.const_mul β)]
  have pointwise (g) : ‖smoothMax ε (process (β • x) g) - β * ⨆ u, ε * ⨆ v, ⟪x u v, g⟫‖ ≤
      log (Fintype.card V) + log (Fintype.card U) := by
    rw [process_smul]
    exact abs_smoothMax_sub_le ε hε _ hβ
  simpa using norm_integral_le_of_norm_le_const (μ := stdGaussian E) (.of_forall pointwise)

section
variable {x y : U → V → E} (orth : ∀ u v u' v', ⟪x u v, y u' v'⟫ = 0)
  (row_eq : ∀ u v v', ‖x u v - x u v'‖ = ‖y u v - y u v'‖)
  (dist_le : ∀ u v u' v', ‖x u v - x u' v'‖ ≤ ‖y u v - y u' v'‖)
include orth row_eq dist_le

/-- The derivative along the interpolation is at most 0 in the first quadrant. -/
private theorem integral_slope_nonpos {a b : ℝ} (hab : 0 ≤ a * b) :
    ∫ g, ε * weightMean ε (process (a • x + b • y) g) (process (b • x + -a • y) g) ∂stdGaussian E ≤ 0 := by
  let n (u v) := a * b * (‖x u v‖ ^ 2 - ‖y u v‖ ^ 2) / 2
  let k (u v u' v') := a * b * (‖y u v - y u' v'‖ ^ 2 - ‖x u v - x u' v'‖ ^ 2) / 2
  have covariance (u v) : process (a • x + b • y) ((b • x + -a • y) u v) =
      fun u' v' => n u v + n u' v' + k u v u' v' := by
    ext u' v'
    simp only [process, n, k, Pi.add_apply, Pi.smul_apply, inner_add_left, inner_add_right, real_inner_smul_right,
      orth, real_inner_comm (x _ _) (y _ _), norm_sub_sq_real, real_inner_comm (x u v), real_inner_comm (y u v)]
    ring
  have k_nonneg (u v u' v') : 0 ≤ k u v u' v' := by
    have sq_le : ‖x u v - x u' v'‖ ^ 2 ≤ ‖y u v - y u' v'‖ ^ 2 := by grw [dist_le]
    exact div_nonneg (mul_nonneg hab (sub_nonneg.2 sq_le)) zero_le_two
  have k_row (u v v') : k u v u v' = 0 := by simp [k, row_eq]
  rw [integral_const_mul, integral_weightMean_process, ← integral_const_mul]
  refine integral_nonpos fun g => ?_
  simp only [covariance, weightMean_logSlope ε _ n k_row, neg_mul, mul_neg, ← mul_assoc, Pi.zero_apply, neg_nonpos]
  exact mul_nonneg (mul_self_nonneg ε) <| softMean_nonneg fun u => softMean_nonneg fun v =>
    softMean_nonneg fun u' => softMean_nonneg (k_nonneg u v u')

/-- The comparison for the smooth form. -/
private theorem integral_smoothMax_le :
    ∫ g, smoothMax ε (process x g) ∂stdGaussian E ≤ ∫ g, smoothMax ε (process y g) ∂stdGaussian E := by
  have deriv_at := hasDerivAt_integral_smoothMax ε x y
  have anti : AntitoneOn (fun θ => ∫ g, smoothMax ε (process (sin θ • x + cos θ • y) g) ∂stdGaussian E)
      (Icc 0 (π / 2)) := by
    refine ordConnected_Icc.antitoneOn_of_hasDerivWithinAt (fun θ _ => (deriv_at θ).hasDerivWithinAt)
      fun θ ⟨θ_nonneg, θ_le⟩ => ?_
    have sin_nonneg : 0 ≤ sin θ := sin_nonneg_of_nonneg_of_le_pi θ_nonneg (by linarith [pi_pos])
    have cos_nonneg : 0 ≤ cos θ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], θ_le⟩
    exact integral_slope_nonpos ε orth row_eq dist_le (mul_nonneg sin_nonneg cos_nonneg)
  have half_pi_nonneg : 0 ≤ π / 2 := by positivity
  simpa using anti (left_mem_Icc.2 half_pi_nonneg) (right_mem_Icc.2 half_pi_nonneg) half_pi_nonneg

end

/-- The comparison for finite sets of indices. -/
private theorem integral_iSup_le {ε : ℝ} (abs_ε : |ε| = 1) (x y : U → V → E) (orth : ∀ u v u' v', ⟪x u v, y u' v'⟫ = 0)
    (row_eq : ∀ u v v', ‖x u v - x u v'‖ = ‖y u v - y u v'‖)
    (dist_le : ∀ u v u' v', ‖x u v - x u' v'‖ ≤ ‖y u v - y u' v'‖) :
    ∫ g, ⨆ u, ε * ⨆ v, ⟪x u v, g⟫ ∂stdGaussian E ≤ ∫ g, ⨆ u, ε * ⨆ v, ⟪y u v, g⟫ ∂stdGaussian E := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  set C := log (Fintype.card V) + log (Fintype.card U) with hC
  set β := (2 * C + 1) / η
  have β_pos : 0 < β := by positivity
  have smooth_le : ∫ g, smoothMax ε (process (β • x) g) ∂stdGaussian E ≤
      ∫ g, smoothMax ε (process (β • y) g) ∂stdGaussian E := by
    refine integral_smoothMax_le ε ?_ ?_ ?_
    · simp [real_inner_smul_left, real_inner_smul_right, orth]
    · simp [← smul_sub, norm_smul, row_eq]
    · simp [← smul_sub, norm_smul, dist_le, β_pos.ne']
  have near_x := abs_le.1 (abs_integral_smoothMax_sub_le ε abs_ε x β_pos.le)
  have near_y := abs_le.1 (abs_integral_smoothMax_sub_le ε abs_ε y β_pos.le)
  refine le_of_mul_le_mul_left ?_ β_pos
  rw [mul_add _ _ η, div_mul_cancel₀ _ hη.ne']
  linarith [near_x.1, near_y.2]

/-! ## Compact sets of indices -/

/-- [DS01, Lemma II.9]: the comparison theorems of Sudakov–Fernique (`ε = 1`) and Gordon (`ε = -1`), for a function
`F` below the iterated supremum of the first process and a function `G` above that of the second one. The two processes
are taken orthogonal to each other and with equal distances within each row. -/
theorem gordon {U V : Type} [PseudoMetricSpace U] [CompactSpace U] [Nonempty U] [PseudoMetricSpace V] [CompactSpace V]
    [Nonempty V] {ε : ℝ} (abs_ε : |ε| = 1) {x y : U → V → E} (hx : Continuous x.uncurry) (hy : Continuous y.uncurry)
    (orth : ∀ u v u' v', ⟪x u v, y u' v'⟫ = 0) (row_eq : ∀ u v v', ‖x u v - x u v'‖ = ‖y u v - y u v'‖)
    (dist_le : ∀ u v u' v', ‖x u v - x u' v'‖ ≤ ‖y u v - y u' v'‖) {F G : E → ℝ} (hF : Integrable F (stdGaussian E))
    (hG : Integrable G (stdGaussian E)) (F_le : ∀ g, F g ≤ ⨆ u, ε * ⨆ v, ⟪x u v, g⟫)
    (le_G : ∀ g, ⨆ u, ε * ⨆ v, ⟪y u v, g⟫ ≤ G g) : ∫ g, F g ∂stdGaussian E ≤ ∫ g, G g ∂stdGaussian E := by
  refine le_of_forall_le_add_mul (z := 2 * ∫ g, ‖g‖ ∂stdGaussian E) (by positivity) fun η hη _ => ?_
  obtain ⟨δ, hδ, close⟩ :=
    Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (hx.prodMk hy)) η hη
  obtain ⟨U', -, U_finite, U_cover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := U)) hδ
  obtain ⟨V', -, V_finite, V_cover⟩ := finite_cover_balls_of_compact (isCompact_univ (X := V)) hδ
  have := U_finite.fintype
  have := V_finite.fintype
  have hU (u : U) : ∃ u' : U', dist u u' < δ := by simpa using U_cover (mem_univ u)
  have hV (v : V) : ∃ v' : V', dist v v' < δ := by simpa using V_cover (mem_univ v)
  have := (hU (Classical.arbitrary U)).nonempty
  have := (hV (Classical.arbitrary V)).nonempty
  have on_nets {z : U → V → E} (hz : ∀ p q : U × V, dist p q < δ → dist (z p.1 p.2) (z q.1 q.2) < η) (g : E) :
      |(⨆ u, ε * ⨆ v, ⟪z u v, g⟫) - ⨆ u : U', ε * ⨆ v : V', ⟪z u v, g⟫| ≤ η * ‖g‖ := by
    have term {u u' v v'} (hu : dist u u' < δ) (hv : dist v v' < δ) : |⟪z u v, g⟫ - ⟪z u' v', g⟫| ≤ η * ‖g‖ := by
      grw [← inner_sub_left, abs_real_inner_le_norm, ← dist_eq_norm, hz (u, v) (u', v') (max_lt hu hv)]
    have row {u u'} (hu : dist u u' < δ) : |ε * (⨆ v, ⟪z u v, g⟫) - ε * ⨆ v : V', ⟪z u' v, g⟫| ≤ η * ‖g‖ := by
      rw [← mul_sub, abs_mul, abs_ε, one_mul]
      exact abs_iSup_sub_iSup_le (fun v => (hV v).imp fun _ => term hu) fun v => ⟨v, term hu (by simpa)⟩
    exact abs_iSup_sub_iSup_le (fun u => (hU u).imp fun _ => row) fun u => ⟨u, row (by simpa)⟩
  have int (z : U → V → E) : Integrable (fun g => ⨆ u : U', ε * ⨆ v : V', ⟪z u v, g⟫) (stdGaussian E) :=
    integrable_iSup fun u => .const_mul (integrable_iSup fun v => IsGaussian.integrable_id.const_inner _) _
  have lower := integral_mono hF ((int x).add (IsGaussian.integrable_fun_id.norm.const_mul η)) fun g => (F_le g).trans
    (sub_le_iff_le_add'.1 (abs_le.1 (on_nets (fun _ _ h => (max_lt_iff.1 (close h)).1) g)).2)
  have upper := integral_mono (int y) (hG.add (IsGaussian.integrable_fun_id.norm.const_mul η)) fun g => by
    linarith [(abs_le.1 (on_nets (fun _ _ h => (max_lt_iff.1 (close h)).2) g)).1, le_G g, Pi.add_apply G (η * ‖·‖) g]
  rw [integral_add' (int x) (IsGaussian.integrable_fun_id.norm.const_mul η), integral_const_mul] at lower
  rw [integral_add' hG (IsGaussian.integrable_fun_id.norm.const_mul η), integral_const_mul] at upper
  linarith [integral_iSup_le abs_ε (fun (u : U') (v : V') => x u v) (fun u v => y u v) (fun _ _ _ _ => orth ..)
    (fun _ _ _ => row_eq ..) fun _ _ _ _ => dist_le ..]

end QL
