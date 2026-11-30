/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Gauss.Family.Score
public import QL.Lattice.Gauss.Law.Basic
import QL.Gauss.Family.Haar
import QL.Gauss.Family.Tilted
import QL.Lattice.Gauss.Tail.Subgauss
import QL.Prob.Measure.Bounded
import QL.Prob.Distance.Score
import QL.Analysis.Measure.Count

/-! # The derivative of a mean under `D_(Λ,s)` in the width; the statistical distance of `D_(Λ,s)` and `D_(Λ,s')` -/

public section

namespace QL

open Euclid InnerProductSpace Real MeasureTheory Topology
open scoped ENNReal

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Λ : Submodule ℤ F} {s : ℝ}

/-- The counting measure on `Λ`, tilted along `y ↦ y / (r σ)` with center `e / r`. -/
private theorem tilted_count {r σ : ℝ} (hΛ : IsDiscreteLattice Λ) (hr : 0 < r) (e : F) [MeasurableSpace Λ]
    [DiscreteMeasurableSpace Λ] (hσ : 0 < σ) :
    (Measure.count.tilted fun y : Λ =>
      -π * ‖((r * σ)⁻¹ • ContinuousLinearMap.id ℝ F) y - r⁻¹ • e‖ ^ 2) =
        (latticeGaussian Λ (r * σ) (σ • e)).toMeasure := by
  have := hΛ
  rw [latticeGaussian, toMeasure_gaussianLaw (gaussSummable_lattice hΛ (by positivity) _)]
  congr with y
  rw [← div_pow, div_eq_inv_mul, ← norm_smul_of_nonneg (by positivity), smul_sub, smul_smul, mul_inv,
    inv_mul_cancel_right₀ hσ.ne']
  rfl

/-- P02 Lemma 5.7 for a lattice, the parameter `ln σ` and the maps `y ↦ y / (r σ)`; `T σ y + a = 2π ⟨x, x + c⟩` for
`x = y / (r σ) - c`, `c = e / r`. The derivative in `ln σ` is `σ F'(σ)`. -/
theorem hasDerivAt_ex_latticeGaussian {r : ℝ} (hΛ : IsDiscreteLattice Λ) (hr : 0 < r) (e : F) {Φ : F → ℝ}
    (h01 : ∀ y, Φ y ∈ Set.Icc 0 1) {T : ℝ → F → ℝ} {a : ℝ}
    (hT : ∀ σ > 0, ∀ y, 2 * π * ⟪r⁻¹ • σ⁻¹ • y - r⁻¹ • e, r⁻¹ • σ⁻¹ • y⟫_ℝ = T σ y + a) :
    ∃ F' : ℝ → ℝ, ContinuousOn F' (Set.Ioi 0) ∧ ∀ σ > 0,
      HasDerivAt (fun σ => (latticeGaussian Λ (r * σ) (σ • e)).expectation fun y => Φ y) (F' σ) σ ∧
      σ * F' σ = (latticeGaussian Λ (r * σ) (σ • e)).expectation (fun y => Φ y * T σ y) -
        (latticeGaussian Λ (r * σ) (σ • e)).expectation (fun y => Φ y) * (latticeGaussian Λ (r * σ) (σ • e)).expectation
          fun y => T σ y := by
  borelize F
  have : DiscreteTopology Λ := hΛ
  have : BorelSpace Λ := Subtype.borelSpace (Λ : Set F)
  have : (Measure.count : Measure Λ).IsAddHaarMeasure := MeasureTheory.isAddHaarMeasure_count
  let M (l : ℝ) : F →L[ℝ] F := (r * exp l)⁻¹ • .id ℝ F
  have deriv (l) (_ : l ∈ Set.univ) : HasDerivAt M (-M l) l := by
    convert (((hasDerivAt_exp l).const_mul r).inv (by positivity)).smul_const (ContinuousLinearMap.id ℝ F) using 1
    rw [← neg_smul]
    congr 1
    field_simp
  have cont : ContinuousOn (-M ·) Set.univ := by fun_prop (disch := intros; positivity)
  have bij (l) (_ : l ∈ Set.univ) : Function.Bijective (M l) :=
    (LinearEquiv.smulOfNeZero ℝ F _ (inv_pos.2 (mul_pos hr (exp_pos l))).ne').bijective
  obtain ⟨each, contDeriv⟩ := hasDerivAt_tilted_haar (φ := Λ.subtype.toAddMonoidHom)
    (AddSubgroup.isClosed_of_discreteTopology (U := Λ.toAddSubgroup)).isClosedEmbedding_subtypeVal
    .count (Φ := fun y => Φ y) .of_discrete (fun y => h01 y) (r⁻¹ • e) isOpen_univ deriv cont bij
  simp only [LinearMap.toAddMonoidHom_coe, Submodule.subtype_apply] at each contDeriv
  have logarithm : ContinuousOn log (Set.Ioi 0) := continuousOn_log.mono fun _ hσ => ne_of_gt hσ
  refine ⟨_, (contDeriv.comp logarithm (Set.mapsTo_univ ..)).mul (continuousOn_inv₀.mono fun _ hσ => ne_of_gt hσ),
    fun σ hσ => ⟨((each _ trivial).2.2.comp σ (hasDerivAt_log hσ.ne')).congr_of_eventuallyEq ?_, ?_⟩⟩
  · filter_upwards [Ioi_mem_nhds hσ] with x hx
    simp only [Function.comp, M, exp_log hx]
    rw [tilted_count hΛ hr e hx, PMF.integral_eq_ex]
  have score (y : F) : 2 * π * ⟪M (log σ) y - r⁻¹ • e, (-M (log σ)) y⟫_ℝ = -(T σ y + a) := by
    rw [← hT σ hσ]
    simp [M, exp_log hσ, smul_smul, mul_comm]
  have integrable := (each (log σ) trivial).2.1
  simp only [score, Function.comp, Pi.mul_apply] at integrable ⊢
  simp only [M, exp_log hσ, tilted_count hΛ hr e hσ, PMF.integral_eq_ex, PMF.integrable_iff_summable]
    at integrable ⊢
  set μ : PMF Λ := latticeGaussian Λ (r * σ) (σ • e)
  have shifted : μ.HasEx fun y => -(T σ y + a) := integrable
  have hasEx : μ.HasEx fun y => T σ y := by
    convert (PMF.HasEx.bdd_mul (.const (-1)) shifted).sub (.const a) using 2
    ring
  have bounded : PMF.Bdd fun y : Λ => Φ y := .of_mem_Icc fun y => h01 y
  change σ * ((μ.expectation (fun y => Φ y) * (μ.expectation fun y => -(T σ y + a)) -
    μ.expectation fun y => Φ y * -(T σ y + a)) * σ⁻¹) = _
  simp only [neg_eq_neg_one_mul (T σ _ + a), mul_left_comm (Φ _), mul_add (Φ _), PMF.ex_const_mul]
  rw [PMF.HasEx.ex_add, PMF.HasEx.ex_add (.bdd_mul bounded hasEx), PMF.ex_const, PMF.ex_mul_const]
  field

/-- P02 Lemma 5.7 for the parameter `ln σ` and `c = 0`. -/
theorem hasDerivAt_ex_cosetLaw (h : IsDiscreteLattice Λ) (hs : 0 < s) {Φ : F → ℝ} (h01 : ∀ x, Φ x ∈ Set.Icc 0 1)
    (l : ℝ) :
    HasDerivAt (fun l => (cosetLaw Λ (s * exp l) 0).expectation Φ)
      (2 * π * ((cosetLaw Λ (s * exp l) 0).expectation (fun x => Φ x * ‖(s * exp l)⁻¹ • x‖ ^ 2) -
        (cosetLaw Λ (s * exp l) 0).expectation Φ * (cosetLaw Λ (s * exp l) 0).expectation fun x =>
          ‖(s * exp l)⁻¹ • x‖ ^ 2)) l := by
  obtain ⟨F', -, deriv⟩ := hasDerivAt_ex_latticeGaussian h hs 0 h01 (T := fun σ y => 2 * π * ‖(s * σ)⁻¹ • y‖ ^ 2)
    (a := 0)
    fun σ _ y => by rw [smul_zero, sub_zero, real_inner_self_eq_norm_sq, smul_smul, mul_inv, add_zero]
  obtain ⟨slope, value⟩ := deriv (exp l) (exp_pos l)
  simp only [smul_zero, mul_left_comm (Φ _), PMF.ex_const_mul] at slope value
  simp only [cosetLaw_zero, PMF.ex_map_eq]
  refine (slope.comp l (hasDerivAt_exp l)).congr_deriv ?_
  rw [mul_comm, value]
  ring

variable (h : IsDiscreteLattice Λ) (hs : 0 < s)
include h hs

/-- The covariance of `‖z/σ‖²` with an event, by the Cauchy-Schwarz inequality. P02, proof of B.2: `‖z/σ‖²` has second
moment, hence variance, at most `0.235 n²`. -/
private theorem abs_cov_normSq_le (A : Set F) :
    |((cosetLaw Λ s 0).expectation fun x => A.indicator 1 x * ‖s⁻¹ • x‖ ^ 2) -
      (cosetLaw Λ s 0).expectation (A.indicator 1) * (cosetLaw Λ s 0).expectation fun x => ‖s⁻¹ • x‖ ^ 2| ≤
        latticeRank Λ / 2 / 2 := by
  have fourth : ((cosetLaw Λ s 0).expectation fun x => (‖s⁻¹ • x‖ ^ 2 - 0) ^ 2) ≤ 0.235 * latticeRank Λ ^ 2 :=
    calc _ = s⁻¹ ^ 4 * (cosetLaw Λ s 0).expectation fun x => ‖x‖ ^ 4 := by
          simp only [← PMF.ex_const_mul, norm_smul, norm_of_nonneg (inv_pos.2 hs).le, sub_zero, ← pow_mul, mul_pow]
      _ ≤ _ := by
          rw [inv_pow, inv_mul_le_iff₀' (by positivity)]
          exact (cosetLaw_ex_pow h hs 0).2.2.2
  exact PMF.abs_cov_le_half A.indicator_one_mem_Icc (by positivity) (Mild.summable_cosetLaw h hs (by fun_prop) 0)
    (fourth.trans (by nlinarith [sq_nonneg (latticeRank Λ : ℝ)]))

/-- The statistical distance of `D_(Y,σ')` and `D_(Y,σ)` is at most `2 n |ln (σ'/σ)|` (P02, proof of B.2). -/
theorem tv_cosetLaw_width_le {s' : ℝ} (hs' : 0 < s') :
    (cosetLaw Λ s 0).totalVariation (cosetLaw Λ s' 0) ≤ 2 * latticeRank Λ * |log (s' / s)| := by
  refine PMF.tv_le_of_hasDerivAt_scale (μ := fun σ => cosetLaw Λ σ 0) hs hs' fun A l _ =>
    ⟨_, hasDerivAt_ex_cosetLaw h hs A.indicator_one_mem_Icc l, ?_⟩
  grw [abs_mul, abs_of_pos two_pi_pos, abs_cov_normSq_le h (by positivity) A, pi_le_four]
  linarith

end QL
