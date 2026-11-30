/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.Base.Lattice.Basic
public import QL.Prob.Pmf.TwoSteps
import QL.Prob.Measure.Bounded
import QL.Gauss.Family.Score
import QL.Gauss.Int.Law
import QL.Gauss.Int.Mass
import QL.Num.Special.Exp
import QL.Prob.Distance.Score
public import QL.Num.Special.Numbers

/-! # The discrete Gaussian on `ℤ` as a function of its center -/

public section

namespace QL

open Real

variable {s : ℝ}

/-- PAPER. P04, proof of Lemma A.5, operation (e): `𝔼 exp(π (v' - c)²/(2 s²)) ≤ 2` for `v' ∼ D_(ℤ,s,c)`. -/
theorem mean_exp_integerGaussianAt_le (hs : 1 ≤ s) (c : ℝ) :
    (Summable fun v => (integerGaussianAt s c).real v * exp (π * (v - c) ^ 2 / (2 * s ^ 2))) ∧
      ((integerGaussianAt s c).expectation fun v => exp (π * (v - c) ^ 2 / (2 * s ^ 2))) ≤ 2 := by
  have s_pos : 0 < s := by linarith
  have sqrt_two : √2 ≤ 1.5 := sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have wider : s ≤ √2 * s := le_mul_of_one_le_left s_pos.le (one_le_sqrt.2 one_le_two)
  have half (v : ℤ) : π * ((v - c) ^ 2 / s ^ 2 - (v - c) ^ 2 / (√2 * s) ^ 2) = π * (v - c) ^ 2 / (2 * s ^ 2) := by
    rw [mul_pow, sq_sqrt zero_le_two]
    ring
  have moment := hasSum_gaussianLaw_mul_exp (gaussSummable_int s_pos c) (gaussSummable_int (s_pos.trans_le wider) c)
  simp only [half, ← integerGaussianAt_eq s_pos] at moment
  have error {t : ℝ} (ht : 1 ≤ t) : 3 * exp (-π * t ^ 2) ≤ 1 / 7 := by
    linarith [exp_neg_pi_mul_le (one_le_pow₀ ht (n := 2))]
  refine ⟨moment.summable, moment.tsum_eq.trans_le ((div_le_iff₀ (intMass_pos s_pos c)).2 ?_)⟩
  refine (intMass_mem_of_le (hs.trans wider) (error (hs.trans wider)) c).2.trans ?_
  nlinarith [(intMass_mem_of_le hs (error hs) c).1]

private theorem hasEx_integerGaussianAt (hs : 0 < s) (c : ℝ) : (integerGaussianAt s c).HasEx fun z => (z : ℝ) := by
  simpa [integerGaussianAt_eq hs, sub_eq_add_neg] using (GaussFamily.width (n := 0) (x₀ := (0 : ℝ)) (c := fun _ => -c)
    contDiffAt_const contDiffAt_const hs.ne').grows.hasEx gaussPoints_int .id

/-- PAPER. P04, proof of Lemma A.5, operation (e): the derivative in `c` of the logarithm of the probability of an
integer `v` is `2π s⁻² (v - 𝔼 v')` for `v' ∼ D_(ℤ,s,c)`. -/
theorem hasDerivAt_log_integerGaussianAt (hs : 0 < s) (c : ℝ) (v : ℤ) :
    HasDerivAt (fun c => log ((integerGaussianAt s c).real v))
      (2 * π / s ^ 2 * (v - (integerGaussianAt s c).expectation fun z => z)) c := by
  simpa [← integerGaussianAt_eq hs, (hasEx_integerGaussianAt hs c).ex_sub (.const c)] using!
    hasDerivAt_log_gaussianLaw_center gaussPoints_int hs 0 1 v c

/-- The mean distance from the center is at most the width. -/
private theorem mean_dist_integerGaussianAt_le (hs : 1 ≤ s) (c : ℝ) :
    ((integerGaussianAt s c).HasEx fun v => |v - c|) ∧ ((integerGaussianAt s c).expectation fun v => |v - c|) ≤ s := by
  obtain ⟨finite : PMF.HasEx _ _, mean⟩ := mean_exp_integerGaussianAt_le hs c
  have growth (v : ℤ) : |v - c| ≤ s / 2 * exp (π * (v - c) ^ 2 / (2 * s ^ 2)) := by
    rw [← sq_abs, show π * |v - c| ^ 2 / (2 * s ^ 2) = π / 2 * (|v - c| / s) ^ 2 by ring,
      ← div_le_iff₀' (by positivity), div_div_eq_mul_div, mul_div_right_comm]
    generalize |v - c| / s = u
    nlinarith [add_one_le_exp (π / 2 * u ^ 2), sq_nonneg (u - 1), pi_gt_three, sq_nonneg u]
  have near := (finite.bdd_mul (.const (s / 2))).of_le fun v _ => (abs_abs _).trans_le (growth v)
  refine ⟨near, (PMF.ex_le_ex fun v _ => growth v).trans ?_⟩
  rw [PMF.ex_const_mul]
  nlinarith

/-- PAPER. P04, proof of Lemma A.5, operation (e): `D_(ℤ,s,c)` and `D_(ℤ,s,c')` are within statistical distance
`10 |c - c'|`. -/
theorem tv_integerGaussianAt_center_le (hs : 1 ≤ s) (c c' : ℝ) :
    (integerGaussianAt s c).totalVariation (integerGaussianAt s c') ≤ 10 * |c - c'| := by
  have s_pos : 0 < s := by linarith
  refine PMF.tv_le_of_score (f := fun _ (v : ℤ) => 2 * π / s ^ 2 * v)
    (fun t v => (div_pos (exp_pos _) (intMass_pos s_pos t)).trans_eq (integerGaussianAt_real s_pos t v).symm)
    (fun t v => by simpa only [PMF.ex_const_mul, mul_sub] using hasDerivAt_log_integerGaussianAt s_pos t v)
    (fun t A => ?_) c c'
  refine (PMF.abs_cov_le_half_ex_abs A.indicator_one_mem_Icc
    ((hasEx_integerGaussianAt s_pos t).bdd_mul (.const _))).trans ?_
  simp only [PMF.ex_const_mul, ← mul_sub, abs_mul]
  grw [(hasEx_integerGaussianAt s_pos t).ex_abs_sub_ex_le t, (mean_dist_integerGaussianAt_le hs t).2,
    abs_of_pos (by positivity), pi_le_four, div_mul_eq_mul_div, div_div,
    div_le_iff₀ (by positivity)]
  nlinarith

end QL
