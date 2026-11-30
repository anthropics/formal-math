/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.CStarAlgebra.Matrix
import QL.Gauss.Process.Gordon
import QL.Num.Real.Error
import Mathlib.Probability.Distributions.Gaussian.Fernique
import QL.Gauss.Inequality.Concentration
import QL.Gauss.Continuous.Std
import QL.Analysis.Metric.Supremum
import QL.Analysis.Matrix.OpNorm

/-! # The extreme singular values of a Gaussian matrix

[DS01, Theorem II.13]: the comparison theorems of Gordon and Slepian on unit spheres bound the means, and Gaussian
concentration gives the tails. -/

namespace QL

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

/-! ## Matrices as points of a Euclidean space -/

variable {R r : ℕ}

local notation "𝔼" => EuclideanSpace ℝ

/-- The product of a matrix and a vector. -/
private noncomputable def mulVec (G : 𝔼 (Fin R × Fin r)) (u : 𝔼 (Fin r)) : 𝔼 (Fin R) := (Matrix.of G.ofLp.curry).lin u

/-- The matrix `v uᵀ`. -/
private abbrev outer (u : 𝔼 (Fin r)) (v : 𝔼 (Fin R)) : 𝔼 (Fin R × Fin r) := matVec (Matrix.vecMulVec v u)

private theorem inner_outer (u : 𝔼 (Fin r)) (v : 𝔼 (Fin R)) (G : 𝔼 (Fin R × Fin r)) :
    ⟪outer u v, G⟫ = ⟪v, mulVec G u⟫ := Matrix.inner_matVec_vecMulVec (.of G.ofLp.curry) v u

private theorem norm_mulVec_le (G : 𝔼 (Fin R × Fin r)) (u : 𝔼 (Fin r)) : ‖mulVec G u‖ ≤ ‖G‖ * ‖u‖ :=
  Matrix.norm_lin_le_frob (.of G.ofLp.curry) u

private theorem abs_norm_mulVec_sub_left (G G' : 𝔼 (Fin R × Fin r)) (u : 𝔼 (Fin r)) :
    |‖mulVec G u‖ - ‖mulVec G' u‖| ≤ ‖G - G'‖ * ‖u‖ := by
  have sub_eq : mulVec G u - mulVec G' u = mulVec (G - G') u := by
    ext
    simp [mulVec, Matrix.mulVec, dotProduct, sub_mul]
  grw [abs_norm_sub_norm_le, sub_eq, norm_mulVec_le]

/-! ## The two processes of [DS01, (12)] on one space -/

variable (R r) in
/-- A matrix `G` and two vectors `h`, `g`. -/
private abbrev Sample : Type := WithLp 2 (𝔼 (Fin R × Fin r) × WithLp 2 (𝔼 (Fin r) × 𝔼 (Fin R)))

/-- The index of the variable `⟪G u, v⟫`. -/
private def matrixPoint (u : 𝔼 (Fin r)) (v : 𝔼 (Fin R)) : Sample R r := WithLp.toLp 2 (outer u v, 0)

/-- The index of the variable `⟪h, u⟫ + ⟪g, v⟫`. -/
private def vectorPoint (u : 𝔼 (Fin r)) (v : 𝔼 (Fin R)) : Sample R r := WithLp.toLp 2 (0, WithLp.toLp 2 (u, v))

private theorem inner_matrixPoint (u : 𝔼 (Fin r)) (v : 𝔼 (Fin R)) (ω : Sample R r) :
    ⟪matrixPoint u v, ω⟫ = ⟪v, mulVec ω.fst u⟫ := by
  simp [matrixPoint, inner_outer]

private theorem inner_vectorPoint (u : 𝔼 (Fin r)) (v : 𝔼 (Fin R)) (ω : Sample R r) :
    ⟪vectorPoint u v, ω⟫ = ⟪u, ω.snd.fst⟫ + ⟪v, ω.snd.snd⟫ := by
  simp [vectorPoint]

private theorem norm_vectorPoint_sub_sq {u u' : 𝔼 (Fin r)} {v v' : 𝔼 (Fin R)} (hu : ‖u‖ = 1) (hu' : ‖u'‖ = 1)
    (hv : ‖v‖ = 1) (hv' : ‖v'‖ = 1) : ‖vectorPoint u v - vectorPoint u' v'‖ ^ 2 =
      ‖matrixPoint u v - matrixPoint u' v'‖ ^ 2 + 2 * ((1 - ⟪u, u'⟫) * (1 - ⟪v, v'⟫)) := by
  simp only [vectorPoint, matrixPoint, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    WithLp.prod_inner_apply, Matrix.inner_vecMulVec_vecMulVec, inner_zero_left, real_inner_comm u u',
      real_inner_comm v v']
  simp only [real_inner_self_eq_norm_sq, hu, hu', hv, hv']
  ring

/-! ## The extreme singular values -/

/-- The largest singular value for `ε = 1`, the negative of the least one for `ε = -1`. -/
private noncomputable def extreme (ε : ℝ) (G : 𝔼 (Fin R × Fin r)) : ℝ :=
  ⨆ u : Metric.sphere (0 : 𝔼 (Fin r)) 1, ε * ‖mulVec G u‖

section
variable {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
include hε

private theorem sign_mul_le {a b c : ℝ} (h : |a - b| ≤ c) : ε * a ≤ ε * b + c := by
  rcases hε with rfl | rfl <;> linarith [abs_le.1 h]

private theorem le_extreme (G : 𝔼 (Fin R × Fin r)) {u : 𝔼 (Fin r)} (hu : ‖u‖ = 1) :
    ε * ‖mulVec G u‖ ≤ extreme ε G := by
  refine le_ciSup (f := fun u : Metric.sphere (0 : 𝔼 (Fin r)) 1 => ε * ‖mulVec G u‖) ⟨‖G‖, ?_⟩ ⟨u, by simpa⟩
  rintro _ ⟨u, rfl⟩
  simpa using sign_mul_le hε (b := 0) (c := ‖G‖) (by simpa using norm_mulVec_le G u)

variable [NeZero r]

private theorem lipschitz_extreme : LipschitzWith 1 (extreme ε : 𝔼 (Fin R × Fin r) → ℝ) := by
  refine .of_le_add fun G G' => ciSup_le fun u => ?_
  calc ε * ‖mulVec G u‖ ≤ ε * ‖mulVec G' u‖ + ‖G - G'‖ * ‖u.1‖ := sign_mul_le hε (abs_norm_mulVec_sub_left ..)
    _ ≤ extreme ε G' + dist G G' := by
      grw [le_extreme hε G' (norm_eq_of_mem_sphere u), norm_eq_of_mem_sphere, mul_one, dist_eq_norm]

variable [NeZero R]

/-- [DS01, (12)] before the lengths are estimated: Gordon's comparison of the two processes. -/
private theorem integral_extreme_le : ∫ G, extreme ε G ∂stdGaussian (𝔼 (Fin R × Fin r)) ≤
    ∫ h, ‖h‖ ∂stdGaussian (𝔼 (Fin r)) + ε * ∫ g, ‖g‖ ∂stdGaussian (𝔼 (Fin R)) := by
  have matrix : MeasurePreserving (fun ω : Sample R r => ω.fst) (stdGaussian _) (stdGaussian _) :=
    measurePreserving_fst_stdGaussian
  have short : MeasurePreserving (fun ω : Sample R r => ω.snd.fst) (stdGaussian _) (stdGaussian _) :=
    measurePreserving_fst_stdGaussian.comp measurePreserving_snd_stdGaussian
  have long : MeasurePreserving (fun ω : Sample R r => ω.snd.snd) (stdGaussian _) (stdGaussian _) :=
    measurePreserving_snd_stdGaussian.comp measurePreserving_snd_stdGaussian
  have int_short : Integrable (fun ω : Sample R r => ‖ω.snd.fst‖) (stdGaussian _) :=
    short.integrable_comp_of_integrable IsGaussian.integrable_fun_id.norm
  have int_long : Integrable (fun ω : Sample R r => ε * ‖ω.snd.snd‖) (stdGaussian _) :=
    (long.integrable_comp_of_integrable IsGaussian.integrable_fun_id.norm).const_mul ε
  have norm_sq_eq (u u' : Metric.sphere (0 : 𝔼 (Fin r)) 1) (v v' : Metric.sphere (0 : 𝔼 (Fin R)) 1) :=
    norm_vectorPoint_sub_sq (norm_eq_of_mem_sphere u) (norm_eq_of_mem_sphere u') (norm_eq_of_mem_sphere v)
      (norm_eq_of_mem_sphere v')
  rw [← matrix.hasLaw.integral_comp (lipschitz_extreme hε).continuous.aestronglyMeasurable,
    ← short.hasLaw.integral_comp continuous_norm.aestronglyMeasurable,
    ← long.hasLaw.integral_comp continuous_norm.aestronglyMeasurable, ← integral_const_mul]
  refine le_of_le_of_eq ?_ (integral_add int_short int_long)
  refine gordon (ε := ε) (by rcases hε with rfl | rfl <;> simp)
    (x := fun (u : Metric.sphere 0 1) (v : Metric.sphere 0 1) => matrixPoint u.1 v.1)
    (y := fun u v => vectorPoint u.1 v.1) (by unfold matrixPoint; fun_prop)
    (by unfold vectorPoint; fun_prop) (by simp [matrixPoint, vectorPoint]) (fun u v v' => ?_) (fun u v u' v' => ?_)
    (matrix.integrable_comp_of_integrable (integrable_of_lipschitz (lipschitz_extreme hε))) (int_short.add int_long)
    (fun ω => le_of_eq ?_) fun ω => ciSup_le fun u => ?_
  · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
    ring
  · have inner_u_le : ⟪u.1, u'.1⟫ ≤ 1 := by simpa using real_inner_le_norm u.1 u'.1
    have inner_v_le : ⟪v.1, v'.1⟫ ≤ 1 := by simpa using real_inner_le_norm v.1 v'.1
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq]
    linarith [mul_nonneg (sub_nonneg.2 inner_u_le) (sub_nonneg.2 inner_v_le)]
  · have norm_eq (w : 𝔼 (Fin R)) : ⨆ v : Metric.sphere 0 1, ⟪v.1, w⟫ = ‖w‖ := by simpa using iSup_add_inner 0 w
    simp only [inner_matrixPoint, norm_eq, extreme, Function.comp_apply]
  · have inner_le : |⟪u.1, ω.snd.fst⟫ - 0| ≤ ‖ω.snd.fst‖ := by simpa using abs_real_inner_le_norm u.1 ω.snd.fst
    simp only [inner_vectorPoint, iSup_add_inner, Function.comp_apply]
    linarith [sign_mul_le hε inner_le]

private theorem extreme_tail {c t : ℝ} (ht : 0 < t)
    (hc : ∫ h, ‖h‖ ∂stdGaussian (𝔼 (Fin r)) + ε * ∫ g, ‖g‖ ∂stdGaussian (𝔼 (Fin R)) ≤ c) :
    (Measure.pi fun _ : Fin R × Fin r => gaussianReal 0 1).real
      {g | ∃ x : Fin r → ℝ, ∑ j, x j ^ 2 = 1 ∧ c + t ≤ ε * √(∑ i, (∑ j, g (i, j) * x j) ^ 2)} < exp (-t ^ 2 / 2) := by
  refine lt_of_le_of_lt ?_ (concentration_lt (lipschitz_extreme (R := R) (r := r) hε) ht)
  rw [← measurePreserving_toLp_stdGaussian.measureReal_preimage
    (isClosed_le continuous_const (lipschitz_extreme hε).continuous).measurableSet.nullMeasurableSet]
  refine measureReal_mono fun g ⟨x, unit, large⟩ => ?_
  calc ∫ G, extreme ε G ∂stdGaussian (𝔼 (Fin R × Fin r)) + t ≤ c + t := by grw [integral_extreme_le hε, hc]
    _ ≤ ε * ‖mulVec (WithLp.toLp 2 g) (WithLp.toLp 2 x)‖ :=
      by simpa [mulVec, Matrix.mulVec, dotProduct, EuclideanSpace.norm_eq] using large
    _ ≤ extreme ε (WithLp.toLp 2 g) := le_extreme hε _ (by simp [EuclideanSpace.norm_eq, unit])

end

/-- PAPER. [DS01, Theorem II.13], as quoted for P04 Lemma 2.8 (c); scaled by `√R`, with the singular values as extreme
values of `‖g x‖`, `‖x‖ = 1`. -/
public theorem gaussianSingular (R r : ℕ) (hr : 1 ≤ r) (hR : r ≤ R) (t : ℝ) (ht : 0 < t) :
    (Measure.pi fun _ : Fin R × Fin r => gaussianReal 0 1).real
      {g | ∃ x : Fin r → ℝ, ∑ j, x j ^ 2 = 1 ∧ √R + √r + t ≤ √(∑ i, (∑ j, g (i, j) * x j) ^ 2)} < exp (-t ^ 2 / 2) ∧
    (Measure.pi fun _ : Fin R × Fin r => gaussianReal 0 1).real
      {g | ∃ x : Fin r → ℝ, ∑ j, x j ^ 2 = 1 ∧ √(∑ i, (∑ j, g (i, j) * x j) ^ 2) ≤ √R - √r - t} < exp (-t ^ 2 / 2) := by
  have : NeZero r := ⟨by omega⟩
  have : NeZero R := ⟨by omega⟩
  have mean_le (n : ℕ) : ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin n)) ≤ √n := by
    simpa using integral_norm_stdGaussian_le (E := EuclideanSpace ℝ (Fin n))
  have gap_le : √R - ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin R)) ≤
      √r - ∫ x, ‖x‖ ∂stdGaussian (EuclideanSpace ℝ (Fin r)) := by
    simpa only [finrank_euclideanSpace_fin] using sqrt_sub_integral_norm_anti
      (E := EuclideanSpace ℝ (Fin r)) (E' := EuclideanSpace ℝ (Fin R)) (by simpa) (by simpa)
  constructor
  · simpa only [one_mul] using
      extreme_tail (R := R) (r := r) (c := √R + √r) (.inl rfl) ht (by linarith [mean_le r, mean_le R])
  · convert extreme_tail (R := R) (r := r) (c := √r - √R) (.inr rfl) ht (by linarith) using 7
    constructor <;> intro <;> linarith

end QL
