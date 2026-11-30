/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P04.Hybrid.Haar
public import QL.P04.Printed.Operator
import QL.Gauss.Int.Mass
public import QL.Algo.Draw.Gaussian.Int
import QL.P04.Machine.Rational
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import QL.P04.Prelim.Wishart
import QL.Algo.Draw.Klein.Rules
import QL.Text.Alg.Law.Chance
import QL.Gauss.Schmidt.Klein
import QL.Num.Logs.Basic
import QL.Analysis.Matrix.Functions
import QL.Analysis.Operator.DetTrace
import QL.Gauss.Int.Law
import QL.Algo.Draw.Gaussian.Cut
public import QL.Num.Special.Numbers
import QL.Analysis.Matrix.Trace

/-! # Paper 4, Appendix A.4: sampling

Rounded Gaussians, Klein's sampler and the perturbation bounds (Lemmas A.2 to A.4); the sampler of `D_(ℤ,s,c)`. -/

public section

namespace QL.P04

open MeasureTheory Matrix Real Euclid Alg Draw
open scoped MatrixOrder ENNReal

/-! ## Rounded Gaussians and Klein's sampler -/

attribute [local fun_prop] Real.measurable_round

@[fun_prop] theorem measurable_roundP (P : ℕ) : Measurable (roundP P) :=
  (Measurable.of_discrete (f := fun z : ℤ => (z : ℝ) / 2 ^ P)).comp (Real.measurable_round.comp (by fun_prop))

private theorem one_le_integral_exp (a : ℝ) : 1 ≤ ∫ u in (-(1 / 2) : ℝ)..(1 / 2), exp (-(a * u)) := by
  have integrable {f : ℝ → ℝ} (hf : Continuous f) : IntervalIntegrable f volume (-(1 / 2)) (1 / 2) :=
    hf.intervalIntegrable ..
  have reflect : ∫ u in (-(1 / 2) : ℝ)..(1 / 2), exp (-(a * u)) = ∫ u in (-(1 / 2) : ℝ)..(1 / 2), exp (a * u) := by
    simpa using intervalIntegral.integral_comp_neg (a := -(1 / 2)) (b := 1 / 2) fun u => exp (a * u)
  calc (1 : ℝ) = ∫ _ in (-(1 / 2) : ℝ)..(1 / 2), 1 := by norm_num
    _ ≤ ∫ u in (-(1 / 2) : ℝ)..(1 / 2), cosh (a * u) := intervalIntegral.integral_mono_on (by norm_num)
        (integrable continuous_const) (integrable (by fun_prop)) fun u _ => one_le_cosh _
    _ = _ := by
        simp only [cosh_eq]
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add (integrable (by fun_prop))
          (integrable (by fun_prop)), ← reflect, add_self_div_two]

/-- The display in the proof of Lemma A.2, in units of `y' = 1/s`: a lower bound for the probability that the rounded
Gaussian of width `s` is the integer `v`. -/
private theorem le_real_round {s : ℝ} (hs : 0 < s) (v : ℤ) :
    exp (-π / (4 * s ^ 2)) * (exp (-π * (v ^ 2 / s ^ 2)) / s) ≤ (Common.realGaussian s).real (round ⁻¹' {v}) := by
  set c := exp (-π / (4 * s ^ 2)) * (exp (-π * (v ^ 2 / s ^ 2)) / s) with hc
  set a := 2 * π * v / s ^ 2 with ha
  have cell : round ⁻¹' {v} = Set.Ico ((v : ℝ) - 1 / 2) (v + 1 / 2) := Set.ext fun _ => round_eq_iff
  have density (y : ℝ) (hy : y ∈ Set.Icc ((v : ℝ) - 1 / 2) (v + 1 / 2)) :
      c * exp (-(a * (y - v))) ≤ gaussianWeight s y / s := by
    have near : (y - v) ^ 2 ≤ 1 / 4 := by nlinarith [hy.1, hy.2]
    rw [gaussianWeight, hc, ha, ← mul_div_assoc, div_mul_eq_mul_div, ← exp_add, ← exp_add, norm_eq_abs, sq_abs]
    gcongr
    field_simp
    nlinarith [pi_pos]
  calc c ≤ c * ∫ u in (-(1 / 2) : ℝ)..(1 / 2), exp (-(a * u)) :=
        le_mul_of_one_le_right (by positivity) (one_le_integral_exp a)
    _ = ∫ y in (v - 1 / 2 : ℝ)..(v + 1 / 2), c * exp (-(a * (y - v))) := by
        rw [intervalIntegral.integral_comp_sub_right fun u => c * exp (-(a * u)), intervalIntegral.integral_const_mul,
          sub_sub_cancel_left, add_sub_cancel_left]
    _ ≤ ∫ y in (v - 1 / 2 : ℝ)..(v + 1 / 2), gaussianWeight s y / s := intervalIntegral.integral_mono_on (by linarith)
        (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..) density
    _ = _ := by
        rw [cell, ← gaussianMeasure_real, gaussianMeasure_real_apply hs measurableSet_Ico, integral_Ico_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by linarith), Module.finrank_self, pow_one]

/-- PAPER. P04 Lemma A.2. -/
theorem lem_rounded {P : ℕ} (_hP : 1 ≤ P) {w : ℝ} (hw : 1 ≤ w) :
    ((Common.realGaussian w).map (roundP P)).totalVariation ((integerGaussian (2 ^ P * w)).toMeasure.map fun v : ℤ =>
      (v : ℝ) / 2 ^ P) ≤
      1 / 4 ^ P := by
  have hs : 0 < 2 ^ P * w := by positivity
  have scaled : (Common.realGaussian w).map (roundP P) =
      ((Common.realGaussian (2 ^ P * w)).map round).toPMF.toMeasure.map fun v : ℤ => (v : ℝ) / 2 ^ P := by
    rw [Measure.toPMF_toMeasure, ← realGaussian_map_const_mul, Measure.map_map .of_discrete Real.measurable_round,
      Measure.map_map (Measurable.of_discrete.comp Real.measurable_round) (by fun_prop)]
    rfl
  set y : ℝ := 1 / (2 ^ P * w) with hy
  have pointwise (v) : exp (-π * y ^ 2 / 4) * (integerGaussian (2 ^ P * w)).real v ≤
      ((Common.realGaussian (2 ^ P * w)).map round).toPMF.real v := by
    rw [integerGaussian_real hs, PMF.real, Measure.toPMF_apply,
      Measure.map_apply (by fun_prop) (.singleton v),
      show -π * y ^ 2 / 4 = -π / (4 * (2 ^ P * w) ^ 2) by rw [hy]; field]
    refine le_trans ?_ (le_real_round hs v)
    gcongr
    exact (poissonSum_int hs).le_mass
  refine scaled ▸ (Measure.tv_map_le _ _ .of_discrete).trans ((PMF.tv_toMeasure ..).trans_le ?_)
  calc _ ≤ 1 - exp (-π * y ^ 2 / 4) := PMF.tv_le_of_real_le (by simpa using pointwise)
    _ ≤ y ^ 2 := by nlinarith [add_one_le_exp (-π * y ^ 2 / 4), pi_le_four, sq_nonneg y]
    _ ≤ 1 / 4 ^ P := by rw [hy]; logs

/-- Lemma A.2 for the integer `2^P ⌊ξ⌉_P`. -/
theorem rounded_int {P : ℕ} (hP : 1 ≤ P) {w : ℝ} (hw : 1 ≤ w) :
    ((Common.realGaussian w).map fun y => round (2 ^ P * y)).totalVariation (integerGaussian (2 ^ P * w)).toMeasure ≤
      1 / 4 ^ P := by
  have numerator (v : ℤ) : round (2 ^ P * (v / 2 ^ P : ℝ)) = v := by
    rw [mul_div_cancel₀ _ (by positivity), round_intCast]
  have mapped := (Measure.tv_map_le _ _ (f := fun y : ℝ => round (2 ^ P * y)) (by fun_prop)).trans (lem_rounded hP hw)
  rw [Measure.map_map (by fun_prop) (measurable_roundP P), Measure.map_map (by fun_prop) .of_discrete] at mapped
  simpa only [Function.comp_def, roundP, numerator, Measure.map_id'] using mapped

section
variable {r : ℕ} {U : Matrix (Fin r) (Fin r) ℚ} {δ : Fin r → ℚ}

/-- The number `t_l = -∑_(j>l) U_lj c_j`. -/
private def kleinCenter (U : Matrix (Fin r) (Fin r) ℚ) (c : Fin r → ℤ) (l : Fin r) : ℚ := -∑ j with l < j, U l j * c j

/-- `cᵀ A c = ∑_l δ_l (c_l - t_l)²` for `A = Uᵀ diag(δ_l) U`. -/
private theorem quad_eq_sum (upper : U.BlockTriangular id) (unit : ∀ l, U l l = 1) (c : Fin r → ℤ) :
    quad (Uᵀ * diagonal δ * U) (fun l => c l) = ∑ l, δ l * (c l - kleinCenter U c l) ^ 2 := by
  have row (l) : (U *ᵥ fun j => (c j : ℚ)) l = c l - kleinCenter U c l := by
    rw [kleinCenter, sub_neg_eq_add, mulVec, dotProduct, Finset.sum_filter, ← Finset.sum_ite_eq_of_mem .univ l
      (fun j => (c j : ℚ)) (Finset.mem_univ l), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain lt | rfl | gt := lt_trichotomy l j
    exacts [by simp [lt, lt.ne], by simp [unit], by simp [upper gt, gt.ne', gt.not_gt]]
  rw [quad_apply, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec, dotProduct]
  exact Finset.sum_congr rfl fun l _ => by rw [mulVec_diagonal, row]; ring

private theorem pivot_pos (hA : (Uᵀ * diagonal δ * U).PosDef) (upper : U.BlockTriangular id) (unit : ∀ l, U l l = 1)
    (l) : 0 < δ l := by
  have invertible : IsUnit U.det := by simp [det_of_isUpperTriangular upper, unit]
  have moved := hA.conjTranspose_mul_mul_same (B := U⁻¹) (mulVec_injective_of_isUnit (isUnit_nonsing_inv_iff.2
    ((isUnit_iff_isUnit_det U).2 invertible)))
  rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ invertible,
    Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ invertible, transpose_one,
    Matrix.one_mul] at moved
  simpa using moved.diag_pos (i := l)

private theorem klein_splits (hA : (Uᵀ * diagonal δ * U).PosDef) (upper : U.BlockTriangular id)
    (unit : ∀ l, U l l = 1) : Klein.Splits (fun l => √(1 / δ l : ℚ)) (fun c l => kleinCenter U c l)
      fun c => quad (re (Uᵀ * diagonal δ * U)) fun l => c l - (0 : Fin r → ℝ) l := by
  have pos (l) : (0 : ℝ) < δ l := mod_cast pivot_pos hA upper unit l
  refine ⟨fun l => by simpa using pos l, fun l c c' same => ?_, fun c => ?_⟩
  · rw [kleinCenter, kleinCenter, Finset.sum_congr rfl fun j hj => by rw [same j (by simpa using hj)]]
  · have squares := congrArg (Rat.cast : ℚ → ℝ) (quad_eq_sum (δ := δ) upper unit c)
    simp only [Pi.zero_apply, sub_zero]
    refine (quad_re ..).trans (squares.trans ?_)
    push_cast
    exact Finset.sum_congr rfl fun l _ => by rw [sq_sqrt (one_div_pos.2 (pos l)).le]; field

private theorem dist_klein {K : ∀ q, PMF (luckSig.Answer q)} (exact : ∀ x, K (.inr x) = integerGaussianAt √x.1 x.2) :
    (klein U δ).Dist (.one K) (Klein.law (fun l => √(1 / δ l : ℚ)) fun c l => kleinCenter U c l) :=
  Klein.dist_pass fun _ _ => .step_bind (.ask (congrArg singleton (exact _)))

/-- PAPER. P04 Lemma A.3, for the text `klein`; the integers are drawn exactly. -/
theorem lem_klein {r : ℕ} {A U : Matrix (Fin r) (Fin r) ℚ} {δ : Fin r → ℚ} {K : ∀ q, PMF (luckSig.Answer q)}
    (exact : ∀ x, K (.inr x) = integerGaussianAt √x.1 x.2) (hA : A.PosDef) (ldl : A = Uᵀ * diagonal δ * U)
    (upper : U.BlockTriangular id) (unit : ∀ l, U l l = 1) (le_one : ∀ l, δ l ≤ 1)
    (small : 7 * r * exp (-π / ⨆ l, (δ l : ℝ)) ≤ 1) : ∃ μ, (klein U δ).Distributed (.fresh K) μ ∧
      μ.totalVariation (formLaw (re A) 0) ≤ 7 * r * exp (-π / ⨆ l, (δ l : ℝ)) := by
  subst ldl
  have pos (l) : (0 : ℝ) < δ l := mod_cast pivot_pos hA upper unit l
  have split := klein_splits hA upper unit
  refine ⟨_, (dist_klein exact).distributed, ?_⟩
  obtain rfl | r_pos := r.eq_zero_or_pos
  · exact (split.tv_law_le le_rfl (by norm_num) fun l => l.elim0).trans_eq (by simp)
  have : Nonempty (Fin r) := ⟨⟨0, r_pos⟩⟩
  set m := ⨆ l, (δ l : ℝ) with hm
  have le_max (l) : (δ l : ℝ) ≤ m := le_ciSup (f := fun l => (δ l : ℝ)) (Set.finite_range _).bddAbove l
  have one_le_inv : 1 ≤ 1 / m := one_le_one_div ((pos ⟨0, r_pos⟩).trans_le (le_max _)) (ciSup_le (mod_cast le_one))
  have wide (l) : 1 / m ≤ (1 / δ l : ℚ) := by exact_mod_cast one_div_le_one_div_of_le (pos l) (le_max l)
  set ζ := 3 * exp (-π / m) with hζ
  have ζ_pos : 0 < ζ := by positivity
  have ζ_le : ζ ≤ 1 / 2 := by
    have one_le : (1 : ℝ) ≤ r := mod_cast r_pos
    nlinarith [exp_pos (-π / m)]
  have error (l) : 3 * exp (-π * √(1 / δ l : ℚ) ^ 2) ≤ ζ := by
    grw [sq_sqrt (by linarith [wide l]), neg_mul, ← wide, mul_one_div, hζ, neg_div]
  calc _ ≤ r * (2 * ζ) := split.tv_law_le ζ_pos.le ζ_le fun l =>
        intMass_mem_of_le (one_le_sqrt.2 (one_le_inv.trans (wide l))) (error l)
    _ ≤ _ := by rw [hζ]; linarith [mul_nonneg r.cast_nonneg (exp_pos (-π / m)).le]

end

/-! ## Perturbation of the covariance -/

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The integration over the subspace, and the Poisson summation formula. -/
private theorem mass_blocks {κ : Type} [Fintype κ] [DecidableEq κ] {Ω : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ} (hΩ : Ω.PosDef) :
    ∫⁻ y, .ofReal (rhoM Ω y) ∂haar (Set.range Sum.inr) = .ofReal (√Ω.det * formMass Ω.toBlocks₁₁ 0) := by
  obtain ⟨hA, -, hD⟩ := posDef_blocks hΩ
  have det_eq := det_eq_mul_det_schurComplement hA.isUnit_det
  have poisson : ∑' z : ι → ℤ, ENNReal.ofReal (rhoM Ω.toBlocks₁₁ fun a => z a) =
      .ofReal (√Ω.toBlocks₁₁.det * formMass Ω.toBlocks₁₁ 0) := by
    simp only [rhoM]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (exp_pos _).le) (gaussSummable_form_zero hA.inv), ← gaussianSum,
      ← formMass_zero, formMass_zero_eq_inv hA.inv, nonsing_inv_nonsing_inv _ hA.isUnit_det, det_nonsing_inv,
      Ring.inverse_eq_inv', sqrt_inv, inv_inv]
  rw [lintegral_haar_sum _ (measurable_rho Ω), Set.preimage_range Sum.inr, Set.preimage_inl_range_inr, haar_univ]
  simp only [rhoM_elim hΩ, ENNReal.ofReal_mul (rhoM_pos _ _).le, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rhoM hD]
  rw [lintegral_mul_const _ (measurable_rho _), lintegral_haar_empty (measurable_rho _), poisson,
    ← ENNReal.ofReal_mul (mul_nonneg (sqrt_nonneg _) (formMass_pos hA 0).le), det_eq, sqrt_mul hA.det_pos.le,
    mul_right_comm]

/-- `ρ_√(cΩ)(𝒦) ≤ c^(r/2) ρ_√Ω(𝒦)` -/
private theorem mass_smul_le (s : Set ι) {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) {c : ℝ} (hc : 1 ≤ c) :
    ∫⁻ y, .ofReal (rhoM (c • Ω) y) ∂haar s ≤ .ofReal √(c ^ Fintype.card ι) * ∫⁻ y, .ofReal (rhoM Ω y) ∂haar s := by
  classical
  let σ := Equiv.sumCompl (· ∉ s)
  have subspace : Set.range Sum.inr = σ ⁻¹' s := by ext (a | a) <;> simpa [σ] using a.2
  have mass {Ω : Matrix ι ι ℝ} (hΩ : Ω.PosDef) :
      ∫⁻ y, .ofReal (rhoM Ω y) ∂haar s = .ofReal (√Ω.det * formMass (Ω.submatrix σ σ).toBlocks₁₁ 0) := by
    rw [← det_submatrix_equiv_self σ, ← mass_blocks (hΩ.submatrix σ.injective), subspace, ← haar_reindex,
      lintegral_map (measurable_rho _) (by fun_prop)]
    simp only [rhoM, inv_submatrix_equiv, quad_submatrix_equiv]
  have hA : (Ω.submatrix σ σ).toBlocks₁₁.PosDef := (posDef_blocks (hΩ.submatrix σ.injective)).1
  rw [mass hΩ, mass (hΩ.smul (by linarith)), ← ENNReal.ofReal_mul (sqrt_nonneg _), det_smul, sqrt_mul (by positivity),
    mul_assoc]
  gcongr
  refine formMass_anti hA (fun x => ?_) 0
  exact (le_mul_of_one_le_left (Matrix.PosSemidef.quad_nonneg hA.posSemidef x) hc).trans_eq
    (congrFun (map_smul quad c _) x).symm

section
variable (s : Set ι) {Ω Ω' : Matrix ι ι ℝ} (hΩ : Ω.PosDef)
include hΩ

private theorem rhoM_mono (le : Ω ≤ Ω') (y) : rhoM Ω y ≤ rhoM Ω' y :=
  exp_le_exp.2 (mul_le_mul_of_nonpos_left (quad_mono (inv_anti hΩ le) y) (neg_nonpos.2 pi_pos.le))

/-- If `Ω ⪯ Ω' ⪯ c Ω`, the density of `D_(𝒦,√Ω')` is at least `c^(-r/2)` times that of `D_(𝒦,√Ω)`. -/
private theorem smul_dgauss_le {c : ℝ} (one_le : 1 ≤ c) (h : Ω ≤ Ω') (h' : Ω' ≤ c • Ω) :
    (c ^ (-(Fintype.card ι : ℝ) / 2)).toNNReal • dgauss s Ω ≤ dgauss s Ω' := by
  set g := √(c ^ Fintype.card ι) with hg
  have g_pos : 0 < g := by positivity
  have inverse : c ^ (-(Fintype.card ι : ℝ) / 2) = g⁻¹ := by logs [hg]
  have mass_le := (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (rhoM_mono (hΩ.of_le h) h' y)).trans
    (mass_smul_le s hΩ one_le)
  refine Measure.le_iff.2 fun A hA => ?_
  rw [inverse, dgauss_eq, dgauss_eq]
  simp only [Measure.smul_apply, withDensity_apply _ hA, smul_eq_mul, ENNReal.smul_def]
  rw [← mul_assoc, ← ENNReal.ofReal, ENNReal.ofReal_inv_of_pos g_pos,
    ← ENNReal.mul_inv (.inl (by simpa using g_pos)) (.inl (by simp))]
  exact mul_le_mul' (ENNReal.inv_le_inv.2 mass_le)
    (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (rhoM_mono hΩ h y))

/-- So the statistical distance is at most `1 - c^(-r/2) ≤ r (c - 1) / 2`. -/
private theorem tv_dgauss_le_of_le {c : ℝ} (one_le : 1 ≤ c) (h : Ω ≤ Ω') (h' : Ω' ≤ c • Ω) :
    (dgauss s Ω).totalVariation (dgauss s Ω') ≤ Fintype.card ι * (c - 1) / 2 := by
  have := isProb_dgauss s hΩ
  have := isProb_dgauss s (hΩ.of_le h)
  have density := smul_dgauss_le s hΩ one_le h h'
  set r := Fintype.card ι
  have power : exp (-(r * (c - 1) / 2)) ≤ c ^ (-(r : ℝ) / 2) := by logs
  calc _ ≤ 1 - c ^ (-(r : ℝ) / 2) :=
        (tv_le_of_smul_le density).trans_eq (by rw [Real.coe_toNNReal _ (by positivity)])
    _ ≤ r * (c - 1) / 2 := by linarith [add_one_le_exp (-(r * (c - 1) / 2))]

/-- Lemma A.4 (a) for `𝒦 = ℤ^a ⊕ ℝ^b` in `ℝ^ι`. -/
theorem tv_dgauss_le (hΩ' : Ω'.PosDef) {δ : ℝ} (h0 : 0 ≤ δ) (h4 : δ ≤ 1 / 4) (lower : (1 - δ) • Ω ≤ Ω')
    (upper : Ω' ≤ (1 + δ) • Ω) : (dgauss s Ω).totalVariation (dgauss s Ω') ≤ 2 * Fintype.card ι * δ := by
  have pos : 0 < 1 - δ := by linarith
  have least : ((1 - δ) • Ω).PosDef := hΩ.smul pos
  have := isProb_dgauss s hΩ
  have := isProb_dgauss s hΩ'
  have := isProb_dgauss s least
  have scaled (a : ℝ) : a • Ω = (a / (1 - δ)) • (1 - δ) • Ω := by rw [smul_smul, div_mul_cancel₀ _ pos.ne']
  have first := tv_dgauss_le_of_le s least (c := 1 / (1 - δ)) ((one_le_div pos).2 (by linarith))
    ((smul_le_smul_of_nonneg_right (by linarith) hΩ.posSemidef.nonneg).trans_eq (one_smul ..))
      ((one_smul ..).symm.trans (scaled 1)).le
  have second := tv_dgauss_le_of_le s least (c := (1 + δ) / (1 - δ)) ((one_le_div pos).2 (by linarith)) lower
    (upper.trans_eq (scaled _))
  have first_factor : 1 / (1 - δ) ≤ 1 + 4 / 3 * δ := (div_le_iff₀ pos).2 (by nlinarith)
  have second_factor : (1 + δ) / (1 - δ) ≤ 1 + 8 / 3 * δ := (div_le_iff₀ pos).2 (by nlinarith)
  grw [first_factor] at first
  grw [second_factor] at second
  refine (Measure.tv_triangle _ (dgauss s ((1 - δ) • Ω)) _).trans ?_
  rw [Measure.tv_comm]
  linarith

end

/-- PAPER. P04 Lemma A.4, part (a), for any Haar measure `μ` of `𝒦`. -/
theorem Printed.ct_cov {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] {Ω Ω' : V →L[ℝ] V} {Λ K : Submodule ℤ V} (hΛ : IsDiscreteLattice Λ)
    (W : Submodule ℝ V) (hK : K = Λ ⊔ W.restrictScalars ℤ) (hs : linearSpan K = ⊤) (hc : IsClosed (K : Set V))
    (μ : Measure K) [μ.IsAddHaarMeasure] {δ : ℝ} (h0 : 0 ≤ δ) (h4 : δ ≤ 1 / 4) (hΩ : IsPosDef Ω) (hΩ' : IsPosDef Ω')
    (h₁ : (1 - δ) • Ω ≤ Ω') (h₂ : Ω' ≤ (1 + δ) • Ω) :
    (dgauss (μ.map Subtype.val) Ω).totalVariation (dgauss (μ.map Subtype.val) Ω') ≤ 2 * Module.finrank ℝ V * δ := by
  classical
  obtain ⟨ι, _, b, s, hb⟩ := exists_coords (Module.Finite.iff_fg.1 (have := hΛ; inferInstance)) W hK hc hs
  let e := coordEquiv b
  have back (Ω) : dgauss (μ.map Subtype.val) Ω = (P04.dgauss s (gramOp b Ω)).map e.symm := by
    rw [← dgauss_map b hc hb μ, Measure.map_map e.symm.continuous.measurable (continuous_dualCoords b).measurable]
    exact Measure.map_id.symm.trans (congrArg (Measure.map · _) (funext e.symm_apply_apply).symm)
  have hG := (posDef_gramOp b).2 hΩ
  have hG' := (posDef_gramOp b).2 hΩ'
  have := P04.isProb_dgauss s hG
  have := P04.isProb_dgauss s hG'
  rw [back, back, Module.finrank_eq_card_basis b]
  refine (Measure.tv_map_le _ _ e.symm.continuous.measurable).trans (tv_dgauss_le s hG hG' h0 h4 ?_ ?_) <;>
    rwa [← map_smul, gramOp_le_iff]

/-- If `(1 - η) H ⪯ H' ⪯ H`, the density of `D_√H` is at every point at least `(1 - η)^(r/2)` times that of `D_√H'`. -/
theorem smul_normalVec_le {H H' : Matrix ι ι ℝ} (hH : H.PosDef) {η : ℝ} (η_nonneg : 0 ≤ η) (η_lt : η < 1)
    (lower : (1 - η) • H ≤ H') (upper : H' ≤ H) :
    ((1 - η) ^ ((Fintype.card ι : ℝ) / 2)).toNNReal • normalVec H' ≤ normalVec H := by
  have pos : 0 < 1 - η := by linarith
  have hH' : H'.PosDef := (hH.smul pos).of_le lower
  have above : H ≤ (1 - η)⁻¹ • H' := by
    simpa [smul_smul, pos.ne'] using smul_le_smul_of_nonneg_left lower (inv_pos.2 pos).le
  have density := smul_dgauss_le Set.univ hH' ((one_le_inv₀ pos).2 (by linarith)) upper above
  rwa [dgauss_univ hH, dgauss_univ hH', inv_rpow pos.le, neg_div, rpow_neg pos.le, inv_inv] at density

/-! ## Rounding of a Gaussian matrix -/

/-- `a⁻¹ = ∫_1^∞ π exp(-π (u - 1) a) du` for `a > 0`. -/
private theorem inv_eq_lintegral {a : ℝ} (ha : 0 < a) :
    ENNReal.ofReal a⁻¹ = ∫⁻ u in Set.Ioi 1, .ofReal (π * exp (-π * (u - 1) * a)) := by
  have rate : -(π * a) < 0 := neg_lt_zero.2 (by positivity)
  have split (u : ℝ) : π * exp (-π * (u - 1) * a) = π * exp (π * a) * exp (-(π * a) * u) := by
    rw [mul_assoc π, ← exp_add]
    ring_nf
  simp only [split]
  rw [← ofReal_integral_eq_lintegral_ofReal ((integrableOn_exp_mul_Ioi rate 1).const_mul _)
    (.of_forall fun _ => by positivity), integral_const_mul, integral_exp_mul_Ioi rate, mul_one, exp_neg]
  exact congrArg _ (by field_simp)

/-- The Laplace transform of a sum of `N` squares of independent Gaussians of width 1. -/
private theorem lintegral_exp_sum_sq (N : ℕ) {u : ℝ} (hu : 1 < u) :
    ∫⁻ g, .ofReal (π * exp (-π * (u - 1) * ∑ p, g p ^ 2)) ∂(Measure.pi fun _ : Fin N × Unit => Common.realGaussian 1) =
      .ofReal (π * u ^ (-N / 2 : ℝ)) := by
  obtain ⟨integrable, value⟩ := integral_exp_norm_sq_gaussianMeasure (F := EuclideanSpace ℝ (Fin N × Unit)) one_pos
    (a := -π * (u - 1)) (by nlinarith [pi_pos])
  rw [gaussianMeasure_eq_pi, integrable_map_measure (by fun_prop) (by fun_prop)] at integrable
  rw [gaussianMeasure_eq_pi, integral_map (by fun_prop) (by fun_prop),
    show 1 - -π * (u - 1) * 1 ^ 2 / π = u by field] at value
  simp only [Function.comp_def, EuclideanSpace.real_norm_sq_eq] at integrable value
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable.const_mul π) (.of_forall fun _ => by positivity),
    integral_const_mul, value, sqrt_eq_rpow, ← rpow_neg (by linarith), ← rpow_natCast, ← rpow_mul (by linarith)]
  congr 3
  simp [field]

/-- The inverse of a sum of `N` squares of independent Gaussians of width 1 has expectation `2π / (N - 2)`. -/
private theorem lintegral_inv_sum_sq {N : ℕ} (hN : 3 ≤ N) :
    ∫⁻ Ω, .ofReal (Ω () ())⁻¹ ∂wishartLaw N (1 : Matrix Unit Unit ℝ) = .ofReal (2 * π / (N - 2)) := by
  have exponent : (-N / 2 : ℝ) < -1 := by num
  have entry (g : Fin N × Unit → ℝ) : ((Matrix.ofPairs g)ᵀ * Matrix.ofPairs g) () () = ∑ p, g p ^ 2 := by
    simp [mul_apply, Matrix.ofPairs, sq, Fintype.sum_prod_type]
  have nonneg : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] fun u => π * u ^ (-N / 2 : ℝ) :=
    (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun u (hu : 1 < u) => by positivity)
  have definite := ae_posDef_wishart (R := N) (by simpa using by omega) (PosDef.one (n := Unit) (R := ℝ))
  rw [lintegral_congr_ae (definite.mono fun Ω hΩ => inv_eq_lintegral hΩ.diag_pos), wishart_eq .one, ← gaussMat_eq_rows,
    gaussMat, lintegral_map (by fun_prop) (by fun_prop), lintegral_map (by fun_prop) (by fun_prop)]
  simp only [entry]
  rw [lintegral_lintegral_swap (by fun_prop),
    setLIntegral_congr_fun measurableSet_Ioi fun u hu => lintegral_exp_sum_sq N hu,
    ← ofReal_integral_eq_lintegral_ofReal ((integrableOn_Ioi_rpow_of_lt exponent one_pos).const_mul _) nonneg,
    integral_const_mul, integral_Ioi_rpow_of_lt exponent one_pos, one_rpow,
    show (-N / 2 + 1 : ℝ) = -((N - 2) / 2) by ring, neg_div_neg_eq]
  congr 1
  field_simp

/-- PAPER. P04, proof of Lemma A.4 (b): each diagonal entry of `(Gᵀ G)⁻¹` has expectation `2π / (R - r - 1)`. -/
theorem lintegral_inv_diag {R : ℕ} (hR : Fintype.card ι + 2 ≤ R) (i : ι) :
    ∫⁻ A, .ofReal (A⁻¹ i i) ∂wishartLaw R (1 : Matrix ι ι ℝ) = .ofReal (2 * π / (R - Fintype.card ι - 1)) := by
  have card_pos : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have sch_one : sch (fun _ : Unit => i) (1 : Matrix ι ι ℝ) = 1 := by ext; simp [sch_apply_self]
  have squares : (wishartLaw R (1 : Matrix ι ι ℝ)).map (sch fun _ : Unit => i) =
      wishartLaw (R - (Fintype.card ι - 1)) 1 := by
    rw [wishart_sch (by omega) .one (Function.injective_of_subsingleton _), sch_one, Fintype.card_unit]
  have h := lintegral_inv_sum_sq (N := R - (Fintype.card ι - 1)) (by omega)
  rw [← squares, lintegral_map (by fun_prop) (by fun_prop), Nat.cast_sub (by omega), Nat.cast_pred card_pos] at h
  convert h using 3
  · simp [sch_apply_self]
  · ring

open scoped Matrix.Norms.L2Operator

/-- `tr((Gᵀ G)⁻¹) < 2π r / (9 n ζ)`, except with probability at most `ζ`. -/
private theorem trace_inv_large {R n : ℕ} (hn : 0 < n) (hr : 0 < Fintype.card ι) (hR : Fintype.card ι + 1 + 9 * n ≤ R)
    {ζ : ℝ} (hζ : 0 < ζ) : gaussMat (Fin R) ι {G | .ofReal (2 * π * Fintype.card ι / (9 * n * ζ)) ≤
      ∑ i, ENNReal.ofReal ((Gᵀ * G)⁻¹ i i)} ≤ .ofReal ζ := by
  set τ := 2 * π * Fintype.card ι / (9 * n * ζ) with hτ
  have τ_pos : 0 < τ := by positivity
  have mean : ∫⁻ A, ∑ i, .ofReal (A⁻¹ i i) ∂wishartLaw R (1 : Matrix ι ι ℝ) ≤ .ofReal ζ * .ofReal τ :=
    calc _ = ∑ i, ∫⁻ A, .ofReal (A⁻¹ i i) ∂wishartLaw R (1 : Matrix ι ι ℝ) :=
          lintegral_finsetSum _ fun i _ => by fun_prop
      _ ≤ ∑ _ : ι, .ofReal (2 * π / (9 * n)) := Finset.sum_le_sum fun i _ =>
          (lintegral_inv_diag (by omega) i).trans_le (by gcongr; num)
      _ = _ := by
          rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity, ← ENNReal.ofReal_mul hζ.le, hτ]
          congr 1
          simp [field]
  have markov : wishartLaw R (1 : Matrix ι ι ℝ) {A | .ofReal τ ≤ ∑ i, ENNReal.ofReal (A⁻¹ i i)} ≤ .ofReal ζ :=
    (meas_ge_le_lintegral_div (by fun_prop) (by simpa using τ_pos) ENNReal.ofReal_ne_top).trans
      (ENNReal.div_le_of_le_mul mean)
  rwa [wishart_eq .one, ← gaussMat_eq_rows, Measure.map_apply (by fun_prop)
    (measurableSet_le measurable_const (by fun_prop))] at markov

/-- For `G = O A^(1/2)` with `A = Gᵀ G` and `E = (G' - G) A^(-1/2)`, the matrix `G'ᵀ G'` is
`A^(1/2) (I + Oᵀ E + Eᵀ O + Eᵀ E) A^(1/2)`; so it lies between `(1 ∓ δ) A` if `2 ‖E‖ + ‖E‖² ≤ δ`. -/
private theorem gram_near {ρ : Type} [Fintype ρ] [DecidableEq ρ] {G G' E : Matrix ρ ι ℝ} (hA : (Gᵀ * G).PosDef)
    (hE : E = (G' - G) * (CFC.sqrt (Gᵀ * G))⁻¹) {δ : ℝ} (small : 2 * ‖E‖ + ‖E‖ ^ 2 ≤ δ) :
    (1 - δ) • (Gᵀ * G) ≤ G'ᵀ * G' ∧ G'ᵀ * G' ≤ (1 + δ) • (Gᵀ * G) := by
  have square := hA.posSemidef.sqrt_mul_transpose
  have symm := transpose_sqrt (Gᵀ * G)
  have unit := hA.isUnit_det_sqrt
  have normalized := inv_sqrt_conj hA
  set S := CFC.sqrt (Gᵀ * G)
  set O := G * S⁻¹ with hO
  have orth : Oᵀ * O = 1 := by
    rw [transpose_nonsing_inv, symm] at normalized
    rw [hO, transpose_mul, transpose_nonsing_inv, symm, ← normalized]
    simp only [Matrix.mul_assoc]
  have split : G' = (O + E) * Sᵀ := by
    rw [hO, hE, ← Matrix.add_mul, add_sub_cancel, symm, nonsing_inv_mul_cancel_right _ _ unit]
  have expansion : G'ᵀ * G' = S * (1 + (Oᵀ * E + Eᵀ * O + Eᵀ * E)) * Sᵀ := by
    rw [split, transpose_mul, transpose_transpose, transpose_add, ← orth]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    abel
  have norm_le : ‖Oᵀ * E + Eᵀ * O + Eᵀ * E‖ ≤ 2 * ‖E‖ + ‖E‖ ^ 2 := by
    grw [norm_add₃_le, l2_opNorm_mul, l2_opNorm_mul, l2_opNorm_transpose_mul, l2_opNorm_transpose,
      l2_opNorm_transpose, l2_opNorm_orth_le orth]
    exact le_of_eq (by ring)
  have error_symm : (Oᵀ * E + Eᵀ * O + Eᵀ * E).IsSymm := by simp [IsSymm, add_comm]
  replace norm_le := norm_le.trans small
  obtain ⟨lower, upper⟩ := (error_symm.norm_le_iff ((norm_nonneg _).trans norm_le)).1 norm_le
  have scaled (a : ℝ) : a • (Gᵀ * G) = S * (a • (1 : Matrix ι ι ℝ)) * Sᵀ := by simp [square]
  rw [expansion, scaled, scaled, sub_smul, add_smul, one_smul, sub_eq_add_neg]
  exact ⟨conj_mono (add_le_add_right lower _) S, conj_mono (add_le_add_right upper _) S⟩

/-- PAPER. P04 Lemma A.4, part (b). -/
theorem ct_gauss {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) (hr : Fintype.card ι ≤ k * n + 1) {P : ℕ} (_hP : 1 ≤ P) {ζ δ : ℝ}
    (hζ : 0 < ζ) (_hζ' : ζ < 1) (hδ : δ = Fintype.card ι * √((11 * k * n : ℕ) / ζ) / 2 ^ P) (h4 : δ ≤ 1 / 4) :
    (gaussMat (Fin (11 * k * n)) ι).real {G | ¬((1 - δ) • (Gᵀ * G) ≤ (G.map (roundP P))ᵀ * G.map (roundP P) ∧
      (G.map (roundP P))ᵀ * G.map (roundP P) ≤ (1 + δ) • (Gᵀ * G))} ≤ ζ := by
  set R := 11 * k * n with hR
  have rows : Fintype.card ι + 1 + 9 * n ≤ R := by nlinarith
  obtain empty | card_pos := (Fintype.card ι).eq_zero_or_pos
  · have := Fintype.card_eq_zero_iff.1 empty
    simp [Subsingleton.elim _ (0 : Matrix ι ι ℝ), hζ.le]
  have : Nonempty ι := Fintype.card_pos_iff.1 card_pos
  have δ_nonneg : 0 ≤ δ := by rw [hδ]; positivity
  have definite := ae_posDef_wishart (R := R) (by omega) (PosDef.one (n := ι) (R := ℝ))
  rw [wishart_eq .one, ← gaussMat_eq_rows] at definite
  refine ENNReal.toReal_le_of_le_ofReal hζ.le
    ((measure_mono_ae ?_).trans (trace_inv_large (by omega) card_pos rows hζ))
  filter_upwards [ae_of_ae_map (by fun_prop) definite] with G hG far
  by_contra small
  have inv_le : ‖(Gᵀ * G)⁻¹‖ ≤ 2 * π * Fintype.card ι / (9 * n * ζ) := by
    refine le_trans (by simpa using hG.inv.posSemidef.norm_pow_le_trace one_ne_zero) (not_lt.1 fun h => small ?_)
    exact (ENNReal.ofReal_le_ofReal h.le).trans_eq (ENNReal.ofReal_sum_of_nonneg fun i _ => hG.inv.diag_pos.le)
  have root_le : ‖(CFC.sqrt (Gᵀ * G))⁻¹‖ ≤ √(2 * π * Fintype.card ι / (9 * n * ζ)) := by
    refine le_sqrt_of_sq_le (le_trans (le_of_eq ?_) inv_le)
    rw [← l2_opNorm_mul_transpose, inv_sqrt_mul_transpose hG.posSemidef]
  have rounding : ‖G.map (roundP P) - G‖ ≤ √(R * Fintype.card ι) * (1 / 2 ^ P / 2) := by
    simpa using (l2_opNorm_le_frob (A := G.map (roundP P) - G)).trans
      (frob_le_of_abs_le (by positivity) fun i j => abs_round_sub P (G i j))
  set E := (G.map (roundP P) - G) * (CFC.sqrt (Gᵀ * G))⁻¹ with hE
  have norm_E : ‖E‖ ≤ 1 / 2 * √(2 * π / (9 * n)) * δ := by
    grw [hE, l2_opNorm_mul, rounding, root_le, hδ]
    logs
  have constant : √(2 * π / (9 * n)) ≤ 2 / 3 := sqrt_le_iff.2 ⟨by norm_num, by num [pi_le_four]⟩
  refine far (gram_near hG hE ?_)
  grw [norm_E, constant]
  nlinarith

/-! ## The sampler of `D_(ℤ,s,c)` -/

/-- The distribution of the outcome of a trial. -/
@[expose] noncomputable def trialLaw (sq c : ℚ) (ν : ℕ) : PMF (Option ℤ) :=
  intTryLaw sq c (low sq c ν) (width sq c ν) (2 * ν)

/-- The distribution of the output of the sampler. -/
@[expose] noncomputable def sampleLaw (sq c : ℚ) (ν : ℕ) : PMF ℤ := PMF.firstOf (trialLaw sq c ν) (ν ^ 3) ⌊c⌋

variable {sq c : ℚ} {ν : ℕ}

theorem dist_sampleZ (sq c : ℚ) (ν : ℕ) : (sampleZ sq c ν).Dist .fair (sampleLaw sq c ν) := dist_intFrom

theorem event_sampleZ (sq c : ℚ) (ν : ℕ) : (sampleZ sq c ν).Event := trivial

/-- `s ≤ s' ≤ 2s` -/
theorem sqrtUp_bounds_two_mul (hs : 1 ≤ sq) : √sq ≤ sqrtUp sq ∧ sqrtUp sq ≤ 2 * √sq := by
  have one_le : 1 ≤ √(sq : ℝ) := one_le_sqrt.2 (mod_cast hs)
  exact ⟨(sqrtUp_bounds sq).1, by linarith [(sqrtUp_bounds sq).2]⟩

/-- On every run `|v - c| ≤ ν s'`. -/
theorem sure_sampleZ {ans} (hν : 1 ≤ ν) : (sampleZ sq c ν).Sure ans fun v => |v - c| ≤ ν * sqrtUp sq := by
  refine (sure_intFrom (width_pos hν)).mono fun v h => h.elim ?_ mem_window.2
  rintro rfl
  exact (abs_floor_sub_le c).trans (one_le_mul_sqrtUp hν sq)

/-- A cruder bound, for every `ν`. -/
theorem sure_sampleZ_rat {ans} (hs : 1 ≤ sq) :
    (sampleZ sq c ν).Sure ans fun v => |v - c| ≤ (ν + 1) * (sq + 1) := by
  rcases ν.eq_zero_or_pos with rfl | hν
  · rintro _ ⟨_ | x, ⟨r, o, e⟩, _, -, rfl⟩
    · simp only [Option.getD_none, Nat.cast_zero]
      linarith [abs_floor_sub_le c]
    · have no_trial := Sure.forEachUntil (P := ⊥) (fun _ _ => True) trivial (by simp) r o
      cases r <;> simp_all
  refine (sure_sampleZ hν).mono fun v h => h.trans ?_
  have above_le_sq : (sqrtUp sq : ℚ) ≤ sq + 1 := by
    have root_le : √(sq : ℝ) ≤ sq := sqrt_le_self_iff.2 (.inr (mod_cast hs))
    exact_mod_cast ((sqrtUp_bounds sq).2).trans (add_le_add_left root_le 1)
  gcongr
  linarith

/-- The errors of the approximations in `ν³` trials. -/
private theorem rounding_small (hν : 16 ≤ ν) : (ν : ℝ) ^ 3 * (3 * 2⁻¹ ^ (2 * ν)) ≤ 2⁻¹ ^ ν / 4 := by
  logs

private theorem exp_neg_small (hν : 16 ≤ ν) {x : ℝ} (hx : ν ^ 2 / 6 ≤ x) : exp (-x) ≤ 2⁻¹ ^ ν / 16 := by
  logs

/-- `D_(ℤ,s,c)` is concentrated on the integers `v` with `|v - c| ≤ ν s'`. -/
private theorem pr_outside_le (hs : 1 ≤ sq) (hν : 16 ≤ ν) :
    (integerGaussianAt √sq c).prob (Set.Ico (low sq c ν) (low sq c ν + width sq c ν))ᶜ ≤ 6 * (2⁻¹ ^ ν / 16) := by
  refine (pr_compl_window le_rfl ((log_div_pi_le le_rfl le_rfl).trans (mod_cast hs))).trans ?_
  grw [neg_mul, exp_neg_small hν (by nlinarith [pi_gt_three])]

/-- With exact draws, a trial succeeds with probability at least `0.17 / ν`. -/
private theorem le_accept (hs : 1 ≤ sq) (hν : 16 ≤ ν) :
    0.17 / ν ≤ intMass √sq c * (integerGaussianAt √sq c).prob (Set.Ico (low sq c ν) (low sq c ν + width sq c ν)) /
      width sq c ν := by
  have one_le : 1 ≤ √(sq : ℝ) := one_le_sqrt.2 (mod_cast hs)
  have large : (16 : ℝ) ≤ ν := mod_cast hν
  have width_pos : (0 : ℝ) < width sq c ν := mod_cast width_pos (by omega)
  have inside : 0.99 ≤ (integerGaussianAt √sq c).prob (Set.Ico (low sq c ν) (low sq c ν + width sq c ν)) := by
    have tiny : (2⁻¹ : ℝ) ^ ν ≤ 1 / 100 := by logs
    linarith [PMF.pr_compl .. ▸ pr_outside_le (c := c) hs hν]
  have mass : (1 - 0.14) * √sq ≤ intMass √sq c :=
    (intMass_mem_of_le one_le (by linarith [exp_neg_pi_mul_le (one_le_pow₀ (n := 2) one_le)]) c).1
  have narrow : (width sq c ν : ℝ) ≤ 5 * (ν * √sq) := by
    have le : (width sq c ν : ℝ) ≤ 2 * (ν * sqrtUp sq) + 1 := mod_cast width_le (by omega)
    grw [le, (sqrtUp_bounds_two_mul hs).2]
    nlinarith
  grw [← mass, ← inside, narrow]
  logs

/-- P04, Appendix A.4: each trial succeeds with probability at least `1/(6ν)`, for `ν ≥ 16`. -/
theorem trial_succeeds (hs : 1 ≤ sq) (hν : 16 ≤ ν) : 1 / (6 * ν) ≤ (trialLaw sq c ν).prob {none}ᶜ := by
  refine le_trans ?_ (le_pr_intTryLaw (one_pos.trans_le hs) (width_pos (by omega)) (le_accept hs hν))
  have large : (16 : ℝ) ≤ ν := mod_cast hν
  have rounding : ν * (3 * (2⁻¹ : ℝ) ^ (2 * ν)) ≤ 0.003 := by logs
  rw [le_sub_iff_add_le, le_div_iff₀ (by positivity), add_mul, show 1 / (6 * ν : ℝ) * ν = 1 / 6 by field_simp]
  linarith

/-- P04, Appendix A.4: for `ν ≥ 16` the output is within `2^(-ν)` of `D_(ℤ,s,c)`. The trials
are compared with exact trials, which also succeed with probability at least `1/(6ν)`. -/
theorem tv_sampleLaw (hs : 1 ≤ sq) (hν : 16 ≤ ν) :
    (sampleLaw sq c ν).totalVariation (integerGaussianAt √sq c) ≤ 2⁻¹ ^ ν := by
  have rate : 1 / (6 * ν : ℝ) ≤ 0.17 / ν := by num
  have all_fail : exp (-(1 / (6 * ν) * (ν ^ 3 : ℕ))) ≤ 2⁻¹ ^ ν / 16 :=
    exp_neg_small hν (le_of_eq (by push_cast; field_simp))
  refine (tv_intFrom (one_pos.trans_le hs) (width_pos (by omega)) (rate.trans (le_accept hs hν))).trans ?_
  grw [all_fail, pr_outside_le hs hν, Nat.cast_pow, rounding_small hν]
  linarith [pow_pos (inv_pos.2 (two_pos (α := ℝ))) ν]

/-- With Lemma A.2: the sampler gives the integer `2^p ⌊ξ⌉_p` for a Gaussian `ξ` of width `√ρ ≥ 1`, up to the
statistical distance `2^(-ν) + 4^(-p)`. -/
theorem tv_sampleLaw_round {p : ℕ} (hp : 1 ≤ p) {ρ : ℚ} (hρ : 1 ≤ ρ) (hν : 16 ≤ ν) :
    (sampleLaw (4 ^ p * ρ) 0 ν).toMeasure.totalVariation ((Common.realGaussian √ρ).map fun y => round (2 ^ p * y)) ≤
      2⁻¹ ^ ν + 1 / 4 ^ p := by
  have wide : 1 ≤ 4 ^ p * ρ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hρ
  have sampled := tv_sampleLaw (c := 0) wide hν
  rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Real.sqrt_four_pow_mul, Rat.cast_zero, integerGaussianAt_zero,
    ← PMF.tv_toMeasure] at sampled
  exact (Measure.tv_triangle ..).trans
    (add_le_add sampled ((Measure.tv_comm ..).trans_le (rounded_int hp (one_le_sqrt.2 (mod_cast hρ)))))

/-- P04, Appendix A.4: the time is polynomial in `ν` and the bit lengths of `s²` and `c`. -/
derive_poly sampleZ as Brisk ⊤

end QL.P04
