/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Objects
public import QL.P03.Quotient.Accept
import QL.Prob.Test.Planted
import QL.Text.Party.Near
import QL.Num.Bits.Basic
import QL.Prob.Distance.Measure
import QL.Prob.Pmf.Uniform
import QL.Prob.Measure.Mixture

/-! # The trusted definitions of Part 1 in the terms of the library -/

public section

namespace QL.P03

open MeasureTheory Matrix Real

variable {n p : ℕ} {α : Type}

/-- The probability of acceptance on a random input. -/
theorem acc_eq_ex (acc : α → PMF Bool) (μ : PMF α) :
    Cryptography.acceptProbability (μ.bind acc) = μ.expectation fun a => (acc a).real true :=
  (PMF.pr_singleton ..).trans (PMF.real_bind ..)

theorem ex_noiseOnGrid (B : RatMatrix n n) (τ : ℝ) (f : Grid p n → ℝ) :
    (noiseOnGrid B p τ).expectation f = ∫ z, accFn (B.map (↑)) p f z ∂gaussianMeasure (P02.Vec (Fin n)) τ := by
  have round := measurable_roundP_inv (p := p) (B := B.map (↑))
  refine (PMF.integral_comp_eq_ex round ?_ f).symm
  rw [gaussianMeasure_eq_pi, Measure.map_map round (by fun_prop), noiseOnGrid, Measure.toPMF_toMeasure,
    show (B.map (↑) : Matrix _ _ ℝ)⁻¹ = _ from Matrix.inv_map_ringHom (Rat.castHom ℝ) B]
  rfl

theorem advantage_eq (B : RatMatrix n n) (τ : ℝ) (acc : Grid p n → PMF Bool) :
    advantage B p τ acc = gridAdv (B.map (↑)) p (fun y => (acc y).real true) τ := by
  rw [advantage, Cryptography.testAdvantage, Cryptography.signedAdvantage, acc_eq_ex, acc_eq_ex, ex_noiseOnGrid,
    gridAdv, PMF.ex_uniform_eq_div]
  simp [accFn]

theorem isBasis_iff {B : RatMatrix n n} : Common.HasIndependentColumns B ↔ IsUnit B.det := by
  rw [Common.HasIndependentColumns, linearIndependent_cols_iff_isUnit, isUnit_iff_isUnit_det]

/-- PAPER. P03 Definition 6.1, the text after it: a distinguisher and its acceptance function have the same advantage at
every width. -/
theorem adv_accFn_eq_advantage {B : RatMatrix n n} (hB : Common.HasIndependentColumns B) (τ : ℝ)
    (acc : Grid p n → PMF Bool) :
    adv (latM (B.map (↑))) (accFn (B.map (↑)) p fun y => (acc y).real true) τ = advantage B p τ acc :=
  (adv_accFn (isUnit_det_map (Rat.castHom ℝ) (isBasis_iff.1 hB)) τ).trans (advantage_eq ..).symm

theorem shortDual_iff {B : RatMatrix n n} {r : ℝ} {d : RatVector n} :
    ShortDual B r d ↔ toSpace d ∈ Euclid.dual (latM (B.map (↑))) ∧ d ≠ 0 ∧ ‖toSpace d‖ ≤ r := .rfl

/-- The dual lattice in coordinates. -/
theorem mem_dual_lat {B : RatMatrix n n} (hB : IsUnit B.det) {d : RatVector n} :
    toSpace d ∈ Euclid.dual (Common.latticeOf B) ↔ ∀ j, ∃ z : ℤ, (Bᵀ *ᵥ d) j = z := by
  have unit : IsUnit (B.map (↑) : Matrix _ _ ℝ).det := isUnit_det_map (Rat.castHom ℝ) hB
  have cast : (B.map (↑) : Matrix _ _ ℝ)ᵀ *ᵥ (toSpace d).ofLp = fun j => ((Bᵀ *ᵥ d) j : ℝ) := by
    ext j
    simp [toSpace, mulVec, dotProduct]
  change _ ∈ Euclid.dual (latM (B.map (↑) : Matrix _ _ ℝ)) ↔ _
  rw [dual_latM unit.ne_zero, mem_latM_iff_mulVec]
  refine ⟨fun ⟨z, hz⟩ j => ⟨z j, ?_⟩, fun h => ?_⟩
  · rw [hz, mulVec_mulVec, ← transpose_mul, nonsing_inv_mul _ unit, transpose_one, one_mulVec] at cast
    exact_mod_cast (congrFun cast j).symm
  · choose z hz using h
    refine ⟨z, ?_⟩
    simp only [hz, Rat.cast_intCast] at cast
    rw [← cast, mulVec_mulVec, ← transpose_mul, mul_nonsing_inv _ unit, transpose_one, one_mulVec]

end QL.P03
