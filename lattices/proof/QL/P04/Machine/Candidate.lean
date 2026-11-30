/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.LinAlg.Tensor.Two
import QL.LinAlg.Euclid.Norm
import QL.Gauss.Int.Law
public import QL.P04.Machine.Steps
public import QL.P04.Machine.Sampling
import QL.Data.Real.Fun
import QL.Lattice.Smoothing.Smooth
public import QLStatement.P04.Text.Machine
import QL.P04.Machine.Rational
import QL.Analysis.Matrix.Functions
import QL.Gauss.Continuous.Tail

/-! # Paper 4, Appendix A.3: sampling of `x` -/

public section

namespace QL.P04

open MeasureTheory ProbabilityTheory Matrix Real
open scoped MatrixOrder Matrix.Norms.L2Operator

attribute [local fun_prop] Real.measurable_round

variable {n f h ν : ℕ} {K : ℝ}

/-! ### The conditions (7.4) after a small change of `v` -/

section
variable {Q S : Op n f ℝ} {v e : Matrix (Fin n) (Fin f) ℝ} {l : ℝ}

private theorem frob_perturbed (hS : 0 ≤ S.trace) (hv : 1.01 / 2 * S.trace ≤ frobIp v v) (hl : 0.999 ≤ l)
    (he : frob e ^ 2 ≤ S.trace / 10 ^ 6) : 1 / 2 * S.trace ≤ frobIp (l • v + e) (l • v + e) := by
  have l_nonneg : 0 ≤ l := by linarith
  have root_nonneg := sqrt_nonneg S.trace
  rw [← frob_sq_eq] at hv ⊢
  rw [← sq_sqrt hS] at hv he ⊢
  have main : 0.7106 * √S.trace ≤ frob v := le_of_sq_le_sq (by nlinarith) (norm_nonneg _)
  have error : frob e ≤ 0.001 * √S.trace := le_of_sq_le_sq (by nlinarith) (by positivity)
  have triangle : l * frob v ≤ frob e + frob (l • v + e) := by
    simpa [frob_sub_comm (l • v), frob_smul, abs_of_nonneg l_nonneg] using frob_sub_le_add (l • v) (l • v + e) 0
  have scaled : 0.999 * (0.7106 * √S.trace) ≤ l * frob v := mul_le_mul hl main (by positivity) l_nonneg
  have sum : 0.7088 * √S.trace ≤ frob (l • v + e) := by linarith
  nlinarith [pow_le_pow_left₀ (by positivity) sum 2]

private theorem quad_perturbed (hQ : Q.PosSemidef) (hS : 0 ≤ S.trace) (hv : quad Q (vec v) ≤ 0.99 * 24 * S.trace)
    (l_nonneg : 0 ≤ l) (hl : l ≤ 1.001) (he : Q.trace * frob e ^ 2 ≤ S.trace / 10 ^ 6) :
    quad Q (vec (l • v + e)) ≤ 24 * S.trace := by
  have error : quad Q (vec e) ≤ S.trace / 10 ^ 6 := by
    have le_trace := Matrix.PosSemidef.quad_nonneg (Matrix.le_trace_smul PosDef.one hQ) (vec e)
    simp only [inv_one, Matrix.one_mul, quad_apply, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec,
      dotProduct_smul, smul_eq_mul] at le_trace
    exact (sub_nonneg.1 le_trace).trans ((congrArg _ (frob_sq_eq e)).ge.trans he)
  have main : quad Q (l • vec v) ≤ 23.81 * S.trace :=
    calc quad Q (l • vec v) = l ^ 2 * quad Q (vec v) := quad_smul_vec ..
      _ ≤ 1.001 ^ 2 * (0.99 * 24 * S.trace) := by gcongr; exact Matrix.PosSemidef.quad_nonneg hQ _
      _ ≤ 23.81 * S.trace := by linarith
  have cross : Q.bilin (l • vec v) (vec e) ≤ 0.005 * S.trace := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc Q.bilin (l • vec v) (vec e) ^ 2 ≤ quad Q (l • vec v) * quad Q (vec e) := bilin_sq_le hQ ..
      _ ≤ 23.81 * S.trace * (S.trace / 10 ^ 6) := by gcongr; exact Matrix.PosSemidef.quad_nonneg hQ _
      _ ≤ (0.005 * S.trace) ^ 2 := by nlinarith
  rw [show vec (l • v + e) = l • vec v + vec e from rfl, quad_add hQ.isSymm]
  linarith

private theorem norm_perturbed (hd : Dims n f h) (hv : ‖v‖ ^ 2 ≤ 0.99 * 40 * f * h) (l_nonneg : 0 ≤ l) (hl : l ≤ 1.001)
    (he : frob e ≤ 1 / 1000) : ‖l • v + e‖ ^ 2 ≤ 40 * f * h := by
  have one_le : (1 : ℝ) ≤ f * h := by exact_mod_cast Nat.mul_pos hd.one_le (by have := hd.eight; omega)
  have one_le_root := one_le_sqrt.2 one_le
  rw [mul_assoc, ← sq_sqrt (zero_le_one.trans one_le)] at hv ⊢
  have main : ‖v‖ ≤ 6.293 * √(f * h) := le_of_sq_le_sq (by nlinarith) (by positivity)
  have sum : ‖l • v + e‖ ≤ 6.301 * √(f * h) :=
    calc ‖l • v + e‖ ≤ l * ‖v‖ + ‖e‖ := by simpa [norm_smul, abs_of_nonneg l_nonneg] using norm_add_le (l • v) e
      _ ≤ 1.001 * (6.293 * √(f * h)) + 1 / 1000 := by gcongr; exact (l2_opNorm_le_frob e).trans he
      _ ≤ 6.301 * √(f * h) := by linarith
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) sum 2]

end

private theorem Primal.norm_sqrt_le {Q S : Op n f ℝ} (hS : Primal h Q S) : ‖CFC.sqrt S‖ ≤ 1 := le_of_sq_le_sq (by
  rw [← l2_opNorm_mul_transpose, hS.psd.sqrt_mul_transpose, one_pow]
  exact (hS.psd.norm_le_iff zero_le_one).2 (hS.le_one.trans_eq (one_smul ..).symm)) zero_le_one

private theorem norm_tail {ι : Type} [Fintype ι] [DecidableEq ι] :
    (normalVec (1 : Matrix ι ι ℝ)).real {g | √(Fintype.card ι) ≤ norm₂ g} ≤ 0.18 ^ Fintype.card ι := by
  have := gaussianMeasure_tail_one (F := EuclideanSpace ℝ ι) one_pos finrank_euclideanSpace.le (a := 0.18)
  rw [mul_one] at this
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) ?_) this
  rw [gaussianMeasure_eq_pi, normalVec_one]
  simp only [norm₂]
  exact Measure.le_map_apply (WithLp.measurable_toLp 2 (ι → ℝ)).aemeasurable {w | √(Fintype.card ι) ≤ ‖w‖}

private theorem app_mem (μ : ℕ) : (app (2 * π) μ : ℝ) ∈ Set.Icc 1 9 := by
  have := abs_le.1 ((app_spec (2 * π) μ).trans (pow_le_one₀ (by norm_num) (by norm_num)))
  constructor <;> linarith [two_le_pi, pi_le_four]

/-- The width is near `√(2π)`. -/
private theorem width_mem {μ : ℕ} (hμ : (1 / 2 ^ μ : ℝ) ≤ 1 / 10 ^ 6) :
    √(app (2 * π) μ) / √(2 * π) ∈ Set.Icc 0.999 1.001 := by
  have near := app_spec (2 * π) μ
  rw [inv_pow, ← one_div] at near
  obtain ⟨lower, upper⟩ := abs_le.1 (near.trans hμ)
  have := two_le_pi
  rw [← sqrt_div' _ (by positivity)]
  exact ⟨le_sqrt_of_sq_le ((le_div_iff₀ (by positivity)).2 (by linarith)),
    sqrt_le_iff.2 ⟨by norm_num, (div_le_iff₀ (by positivity)).2 (by linarith)⟩⟩

private theorem one_le_width (a μ : ℕ) : 1 ≤ 4 ^ a * app (2 * π) μ :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (mod_cast (app_mem μ).1)

/-- Rounding to multiples of `δ = 2^(-P)` changes the variance `V` of a Gaussian by at most `δ (V + 1)`. -/
private theorem abs_variance_roundP_sub_le (P : ℕ) (w : ℝ) :
    |Var[roundP P; Common.realGaussian w] - w ^ 2 / (2 * π)| ≤ 1 / 2 ^ P * (w ^ 2 / (2 * π) + 1) := by
  set δ : ℝ := 1 / 2 ^ P
  have δ_pos : 0 < δ := by positivity
  have δ_le : δ ≤ 1 := by logs [δ]
  let e (y : ℝ) : ℝ := roundP P y - y
  have e_mem : ∀ᵐ y ∂Common.realGaussian w, e y ∈ Set.Icc (-(δ / 2)) (δ / 2) :=
    .of_forall fun y => abs_le.1 (abs_round_sub P y)
  have e_meas : AEMeasurable e (Common.realGaussian w) := by fun_prop
  have e_mem₂ : MemLp e 2 (Common.realGaussian w) := memLp_of_bounded e_mem e_meas.aestronglyMeasurable 2
  have id_mem₂ : MemLp id 2 (Common.realGaussian w) := memLp_id_gaussianReal 2
  have exact : Var[id; Common.realGaussian w] = w ^ 2 / (2 * π) :=
    variance_id_gaussianReal.trans (coe_toNNReal _ (by positivity))
  have error : Var[e; Common.realGaussian w] ≤ (δ / 2) ^ 2 :=
    (variance_le_sq_of_bounded e_mem e_meas).trans_eq (by ring)
  have combined (t : ℝ) : Var[t • id + e; Common.realGaussian w] =
      t ^ 2 * (w ^ 2 / (2 * π)) + 2 * (t * cov[id, e; Common.realGaussian w]) + Var[e; Common.realGaussian w] := by
    rw [variance_add (id_mem₂.const_smul t) e_mem₂, variance_smul, covariance_smul_left, exact]
  have rounded := combined 1
  rw [show (1 : ℝ) • id + e = roundP P by ext; simp [e]] at rounded
  have upper := (variance_nonneg ..).trans_eq (combined (-δ))
  have lower := (variance_nonneg ..).trans_eq (combined δ)
  have error_nonneg := variance_nonneg e (Common.realGaussian w)
  rw [rounded, abs_le]
  constructor <;> refine le_of_mul_le_mul_left ?_ δ_pos <;> nlinarith [mul_pos δ_pos δ_pos]

/-- P04, Appendix A.3, sampling of `x`: the entries of `ξ` are distributed, up to an error of at most `2^(-ν/8)`, as a
rounded Gaussian of a width near `√(2π)`, whose variance is 1 up to an error of at most `2^(-ν/8)`. -/
theorem rounded_noise (hν : 32 ≤ ν) :
    ((sampleLaw (4 ^ (ν / 4) * app (2 * π) ν) 0 ν).toMeasure.map fun z : ℤ => (z : ℝ) / 2 ^ (ν / 4)).totalVariation
      ((Common.realGaussian √(app (2 * π) ν)).map (roundP (ν / 4))) ≤ 2 ^ (-ν / 8 : ℝ) ∧
    |Var[roundP (ν / 4); Common.realGaussian √(app (2 * π) ν)] - 1| ≤ 2 ^ (-ν / 8 : ℝ) := by
  have small : 8 * (1 / 2 ^ (ν / 4)) ≤ (2 : ℝ) ^ (-ν / 8 : ℝ) := by logs
  have finer : (2⁻¹ : ℝ) ^ ν ≤ 1 / 2 ^ (ν / 4) := by logs
  have unit : (1 / 2 ^ (ν / 4) : ℝ) ≤ 1 := by logs
  have near := abs_le.1 ((app_spec (2 * π) ν).trans finer)
  have wide := (app_mem ν).1
  constructor
  · have sampled := tv_sampleLaw (c := 0) (one_le_width (ν / 4) ν) (by omega : 16 ≤ ν)
    rw [Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Real.sqrt_four_pow_mul, Rat.cast_zero,
      integerGaussianAt_zero, ← PMF.tv_toMeasure] at sampled
    have rounded := lem_rounded (by omega : 1 ≤ ν / 4) (one_le_sqrt.2 wide)
    calc _ ≤ 2⁻¹ ^ ν + 1 / 4 ^ (ν / 4) := (Measure.tv_triangle ..).trans
          (add_le_add ((Measure.tv_map_le _ _ .of_discrete).trans sampled) ((Measure.tv_comm ..).trans_le rounded))
      _ ≤ _ := by logs
  · have variance := abs_le.1 (abs_variance_roundP_sub_le (ν / 4) √(app (2 * π) ν))
    rw [sq_sqrt (zero_le_one.trans wide)] at variance
    have ratio : |app (2 * π) ν / (2 * π) - 1| ≤ 1 / 2 ^ (ν / 4) := by
      rw [div_sub_one two_pi_pos.ne', abs_div, abs_of_pos two_pi_pos]
      exact (div_le_self (abs_nonneg _) (by linarith [two_le_pi])).trans (abs_le.2 near)
    obtain ⟨lower, upper⟩ := abs_le.1 ratio
    rw [abs_le]
    constructor <;> nlinarith [show (0 : ℝ) < 1 / 2 ^ (ν / 4) by positivity]

variable {Q S R : Op n f ℚ}

/-- The vector `Σ̂ ξ`, where `ξ` is the rounded vector `w g`, satisfies (7.4) if `Σ^(1/2) √(2π) g` does, with constants
that are better by one percent, and `g` is not long. -/
private theorem good_rounded (hQ : Fit h ν K Q) (hS : Primal h (re Q) (re S))
    (hR : frob (re R - CFC.sqrt (re S)) ≤ 2 * K ^ 2 * (1 / 2 ^ (ν / 4))) {g : Fin n × Fin f → ℝ}
    (hg : norm₂ g ≤ √(Fintype.card (Fin n × Fin f)))
    (hv : GoodBy (1.01 / 2) (0.99 * 24) (0.99 *
      40) h (re Q) (re S) (Matrix.ofPairs ((√(2 * π) • CFC.sqrt (re S)) *ᵥ g))) :
    GoodV h (re Q) (re S) (Matrix.ofPairs (re R *ᵥ fun p => roundP (ν / 4) (√(app (2 * π) ν) * g p))) := by
  obtain ⟨hp, hd, psd, trace_le⟩ := hQ
  obtain ⟨ratio_ge, ratio_le⟩ := width_mem (μ := ν) (by powers hp)
  have w_le : √(app (2 * π) ν : ℝ) ≤ 3 := sqrt_le_iff.2 ⟨by norm_num, (app_mem ν).2.trans (by norm_num)⟩
  have w_nonneg := sqrt_nonneg (app (2 * π) ν : ℝ)
  generalize √(app (2 * π) ν : ℝ) = w at *
  set ξ : Fin n × Fin f → ℝ := fun p => roundP (ν / 4) (w * g p)
  have dim_le : √(Fintype.card (Fin n × Fin f)) ≤ K := sqrt_le_iff.2 ⟨by positivity, hp.card_le hd⟩
  have rounding : norm₂ (ξ - w • g) ≤ K * (1 / 2 ^ (ν / 4)) := by
    grw [← dim_le]
    exact PiLp.norm_le_sqrt_card_mul (by positivity) fun p =>
      (abs_round_sub (ν / 4) (w * g p)).trans (half_le_self (by positivity))
  have ξ_le : norm₂ ξ ≤ 6 * K := by
    grw [← sub_add_cancel ξ (w • g), norm₂_add_le, rounding, norm₂_smul, abs_of_nonneg w_nonneg, hg, dim_le, w_le]
    powers hp
  set e := CFC.sqrt (re S) *ᵥ (ξ - w • g) + (re R - CFC.sqrt (re S)) *ᵥ ξ with e_def
  have split : re R *ᵥ ξ = (w / √(2 * π)) • (√(2 * π) • CFC.sqrt (re S)) *ᵥ g + e := by
    rw [e_def, smul_mulVec, smul_smul, div_mul_cancel₀ _ (by positivity), mulVec_sub, sub_mulVec, mulVec_smul]
    abel
  have error : frob (Matrix.ofPairs e) ≤ K ^ 4 * (1 / 2 ^ (ν / 4)) := by
    refine (frob_eq_norm₂ _).trans_le ((norm₂_add_le _ _).trans ?_)
    grw [norm₂_mulVec_le, hS.norm_sqrt_le, rounding, norm₂_mulVec_le, l2_opNorm_le_frob, hR, ξ_le]
    powers hp
  have trace_ge := hS.le_trace psd
  have trace_nonneg := psd.trace_nonneg
  have ratio_nonneg : 0 ≤ w / √(2 * π) := by positivity
  obtain ⟨frob_ge, quad_le, norm_le⟩ := hv
  rw [split]
  refine ⟨frob_perturbed (e := Matrix.ofPairs e) hS.psd.trace_nonneg frob_ge ratio_ge ?_,
    quad_perturbed (e := Matrix.ofPairs e) psd hS.psd.trace_nonneg quad_le ratio_nonneg ratio_le ?_,
    norm_perturbed (e := Matrix.ofPairs e) hd norm_le ratio_nonneg ratio_le ?_⟩
  all_goals
    grw [error]
    powers hp [(hp.Ψ_mem hd).1, hd.Ψ_pos]

private theorem measurableSet_bad : MeasurableSet {ξ | ¬GoodV h (re Q) (re S) (Matrix.ofPairs (re R *ᵥ ξ))} :=
  ((measurableSet_goodBy ..).preimage (by fun_prop)).compl

/-- For a vector `ξ` of rounded Gaussians, `Σ̂ ξ` violates (7.4) with probability at most `1 - 0.037` plus the
probability that a Gaussian vector is long. -/
private theorem real_bad_rounded (hQ : Fit h ν K Q) (four : 4 ≤ n) (hS : Primal h (re Q) (re S))
    (hR : frob (re R - CFC.sqrt (re S)) ≤ 2 * K ^ 2 * (1 / 2 ^ (ν / 4))) :
    (Measure.pi fun _ => (Common.realGaussian √(app (2 * π) ν)).map (roundP (ν / 4))).real
      {ξ | ¬GoodV h (re Q) (re S) (Matrix.ofPairs (re R *ᵥ ξ))} ≤ 1 - 0.037 + 0.18 ^ 4 := by
  set w := √(app (2 * π) ν : ℝ)
  let exact (g : Fin n × Fin f → ℝ) := Matrix.ofPairs ((√(2 * π) • CFC.sqrt (re S)) *ᵥ g)
  let margin := {v | GoodBy (1.01 / 2) (0.99 * 24) (0.99 * 40) h (re Q) (re S) v}
  have exact_meas : Measurable exact := by unfold exact; fun_prop
  have margin_meas : MeasurableSet margin := measurableSet_goodBy ..
  have law : (Measure.pi fun _ => (Common.realGaussian w).map (roundP (ν / 4))) =
      (normalVec (1 : Op n f ℝ)).map fun g p => roundP (ν / 4) (w * g p) := by
    have entry :
        (Common.realGaussian w).map (roundP (ν / 4)) = (Common.realGaussian 1).map fun y => roundP (ν / 4) (w * y) := by
      rw [← mul_one w, ← realGaussian_map_const_mul, Measure.map_map (by fun_prop) (by fun_prop), mul_one]
      rfl
    rw [entry, normalVec_one, ← Measure.pi_map_pi fun _ => by fun_prop]
  have likely : 0.037 < (normalVec 1).real (exact ⁻¹' margin) := by
    have cov : (2 * π) • re S = (√(2 * π) • CFC.sqrt (re S)) * 1 * (√(2 * π) • CFC.sqrt (re S))ᵀ := by
      rw [Matrix.mul_one, transpose_smul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_self_sqrt (by positivity),
        hS.psd.sqrt_mul_transpose]
    have margin_prob := high_margin hQ.dims hQ.psd hS
    rwa [gaussLaw_eq hS.psd, cov, ← normalVec_map PosSemidef.one, Measure.map_map (by fun_prop) (by fun_prop),
      map_measureReal_apply (by exact exact_meas) margin_meas] at margin_prob
  have four_le : 4 ≤ Fintype.card (Fin n × Fin f) := by simpa using Nat.mul_le_mul four hQ.dims.one_le
  have cover : (fun g p => roundP (ν / 4) (w * g p)) ⁻¹' {ξ | ¬GoodV h (re Q) (re S) (Matrix.ofPairs (re R *ᵥ ξ))} ⊆
      (exact ⁻¹' margin)ᶜ ∪ {g | √(Fintype.card (Fin n × Fin f)) ≤ norm₂ g} := fun g bad => by
    by_contra neither
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at neither
    exact bad (good_rounded hQ hS hR (not_le.1 neither.2).le neither.1)
  rw [law, map_measureReal_apply (by fun_prop) measurableSet_bad]
  grw [measureReal_mono cover, measureReal_union_le, probReal_compl_eq_one_sub (exact_meas margin_meas), ← likely,
    norm_tail, pow_le_pow_of_le_one (by norm_num) (by norm_num) four_le]

/-- The vector `v` satisfies (7.4) with probability at least 1/30. -/
private theorem pr_bad (hQ : Fit h ν K Q) (four : 4 ≤ n) (hS : Primal h (re Q) (re S))
    (hR : frob (re R - CFC.sqrt (re S)) ≤ 2 * K ^ 2 * (1 / 2 ^ (ν / 4))) :
    (PMF.pi fun _ => sampleLaw (4 ^ (ν / 4) * app (2 * π) ν) 0 ν).prob
      {z | ¬GoodV h (re Q) (re S) (re (drawn ν R z))} ≤ 29 / 30 := by
  have hp := hQ.prec
  let entry := (sampleLaw (4 ^ (ν / 4) * app (2 * π) ν) 0 ν).toMeasure.map fun z : ℤ => (z : ℝ) / 2 ^ (ν / 4)
  have drawn_eq (z) : re (drawn ν R z) = Matrix.ofPairs (re R *ᵥ fun p => (z p : ℝ) / 2 ^ (ν / 4)) := by
    ext i j
    refine (congrFun (cast_mulVec _ _) (i, j)).trans ?_
    simp [Matrix.ofPairs]
  have law : (PMF.pi fun _ => sampleLaw (4 ^ (ν / 4) * app (2 * π) ν) 0 ν).prob
      {z | ¬GoodV h (re Q) (re S) (re (drawn ν R z))} =
      (Measure.pi fun _ => entry).real {ξ | ¬GoodV h (re Q) (re S) (Matrix.ofPairs (re R *ᵥ ξ))} := by
    rw [← Measure.pi_map_pi fun _ => by fun_prop, map_measureReal_apply (by fun_prop) measurableSet_bad,
      ← PMF.toMeasure_pi, PMF.real_toMeasure _ .of_discrete]
    simp only [drawn_eq]
    rfl
  have near : (Measure.pi fun _ : Fin n × Fin f => entry).totalVariation
      (Measure.pi fun _ => (Common.realGaussian √(app (2 * π) ν)).map (roundP (ν / 4))) ≤ 1 / 10 ^ 5 := by
    refine (Measure.tv_pi_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun _ _ =>
      (rounded_noise (by powers hp)).1).trans ?_)
    rw [nsmul_eq_mul, Finset.card_univ]
    powers hp [hp.card_le hQ.dims]
  calc _ = _ := law
    _ ≤ 1 - 0.037 + 0.18 ^ 4 + 1 / 10 ^ 5 :=
        (Measure.real_le_add_tv _ _ measurableSet_bad).trans (add_le_add (real_bad_rounded hQ four hS hR) near)
    _ ≤ 29 / 30 := by norm_num

/-- P04, Appendix A.3, sampling of `x`: the approximation `Σ̂` of `Σ^(1/2)`, with entries in `2^(-⌊ν/4⌋) ℤ`. -/
theorem root_near (hQ : Fit h ν K Q) (hS : Primal h (re Q) (re S)) {E : Eigen (Fin n × Fin f)}
    (hE : Diagonalizes ν S E) :
    frob (re (roundMat (ν / 4) (E.sqrt ν)) - CFC.sqrt (re S)) ≤ 2 * K ^ 2 * (1 / 2 ^ (ν / 4)) := by
  grw [frob_sub_le_add _ (re (E.sqrt ν)), frob_roundMat_sub, hE.sqrt hS.psd, hQ.prec.card_le hQ.dims]
  powers hQ.prec

private theorem fits_primal (hQ : Fit h ν K Q) (hS : Primal h (re Q) (re S)) : Fits ν S := by
  have card := hQ.prec.card_le hQ.dims
  refine hQ.prec.fits 2 2 card ((frob_le_trace hS.psd).trans (le_trans ?_ card))
  simpa using (le_iff.1 hS.le_one).trace_nonneg

/-- The entries of `v` have polynomial bit lengths. -/
private theorem abs_drawn_le (hQ : Fit h ν K Q) (hS : Primal h (re Q) (re S))
    (hR : frob (re R - CFC.sqrt (re S)) ≤ 2 * K ^ 2 * (1 / 2 ^ (ν / 4))) {z : Fin n × Fin f → ℤ}
    (hz : ∀ p, |(z p : ℚ)| ≤ (ν + 1) * (4 ^ (ν / 4) * app (2 * π) ν + 1)) (i j) : |drawn ν R z i j| ≤ 2 ^ ν := by
  have hp := hQ.prec
  have entry (p q) : |(R p q : ℝ)| ≤ 2 := by
    have small : 2 * K ^ 2 * (1 / 2 ^ (ν / 4)) ≤ 1 := by powers hp
    refine (abs_le_l2_opNorm (re R) p q).trans ?_
    linarith [norm_le_insert' (re R) (CFC.sqrt (re S)), l2_opNorm_le_frob (re R - CFC.sqrt (re S)), hS.norm_sqrt_le]
  have noise (p) : |(z p / 2 ^ (ν / 4) : ℝ)| ≤ 80 * (2 ^ (ν / 4)) ^ 2 := by
    have prec_le : ν + 1 ≤ 4 * 2 ^ (ν / 4) := by have := (ν / 4).lt_two_pow_self; omega
    have bound : |(z p : ℝ)| ≤ (ν + 1) * (4 ^ (ν / 4) * app (2 * π) ν + 1) := mod_cast hz p
    grw [abs_div, bound, (app_mem ν).2]
    logs
  rw [← Rat.cast_le (K := ℝ)]
  push_cast [drawn, ofPairs_apply, mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (2 * (80 * (2 ^ (ν / 4)) ^ 2))
    fun p _ => (abs_mul ..).trans_le (mul_le_mul (entry _ p) (noise p) (abs_nonneg _) zero_le_two)).trans ?_)
  rw [nsmul_eq_mul, Finset.card_univ]
  powers hp [hp.card_le hQ.dims]

private theorem onGrid_drawn (W : Op n f ℚ) (z) : MDen (2 ^ (2 * (ν / 4))) (drawn ν (roundMat (ν / 4) W) z) :=
  fun i j => .sum fun p _ => ((onGrid_roundMat _ W (i, j) p).mul (.grid ⟨z p, rfl⟩)).of_dvd (by rw [two_mul, pow_add])

/-- What is used of `Σ̂ = R`. -/
structure NearRoot (ν : ℕ) (K : ℝ) (S R : Op n f ℚ) : Prop where
  grid : ∃ W, R = roundMat (ν / 4) W
  near : frob (re R - CFC.sqrt (re S)) ≤ 2 * K ^ 2 * (1 / 2 ^ (ν / 4))

theorem rootHat_onGrid : (rootHat ν S).Sure ⊤ fun R => ∃ W, R = roundMat (ν / 4) W := .bind' fun _ _ => .step ⟨_, rfl⟩

theorem drawV_onGrid [Draw.Reals] {w} (hR : ∃ W, R = roundMat (ν / 4) W) :
    (drawV ν w R).Sure ⊤ (MDen (2 ^ (2 * (ν / 4)))) :=
  have ⟨W, grid⟩ := hR
  .bind' fun z _ => .step (grid ▸ onGrid_drawn W z)

theorem rootHat_sure (hQ : Fit h ν K Q) (hS : Primal h (re Q) (re S)) : (rootHat ν S).Sure ⊤ (NearRoot ν K S) :=
  .bind (diagonalize_sure (symm_of_psd hS.psd) (fits_primal hQ hS)) fun _ hE => .step ⟨⟨_, rfl⟩, root_near hQ hS hE⟩

theorem drawV_sure (hQ : Fit h ν K Q) (hS : Primal h (re Q) (re S)) (hR : NearRoot ν K S R) :
    (drawV ν (4 ^ (ν / 4) * app (2 * π) ν) R).Sure ⊤ fun v =>
      MDen (2 ^ (2 * (ν / 4))) v ∧ ∀ i j, |v i j| ≤ 2 ^ ν := by
  obtain ⟨⟨W, rfl⟩, near⟩ := hR
  exact .bind (.tab fun _ => sure_sampleZ_rat (one_le_width _ _)) fun z hz =>
    .step ⟨onGrid_drawn _ z, abs_drawn_le hQ hS near (by simpa using hz)⟩

theorem drawV_prob (hQ : Fit h ν K Q) (hS : Primal h (re Q) (re S)) (hR : NearRoot ν K S R) (four : 4 ≤ n) :
    (drawV ν (4 ^ (ν / 4) * app (2 * π) ν) R).prob .fair (fun v => ¬GoodV h (re Q) (re S) (re v)) ≤
      ENNReal.ofReal (29 / 30) := by
  refine (((Alg.Law.tab fun _ => dist_sampleZ _ _ _).map_step _).prob _).trans_le (ENNReal.ofReal_le_ofReal ?_)
  rw [PMF.pr_map]
  exact pr_bad hQ four hS hR.near

variable {Γ : Ctx} {ν n f h : Γ.ι → ℕ} {K : Γ.ι → ℝ} {Q S R : ∀ i, Op (n i) (f i) ℚ}

theorem timed_rootHat (hν : PolyU Γ ν) (hS : Poly Γ S) (fit : ∀ i, Fit (h i) (ν i) (K i) (Q i))
    (primal : ∀ i, Primal (h i) (re (Q i)) (re (S i))) : Brisk Γ (fun _ => ⊤) fun i => rootHat (ν i) (S i) :=
  .bind (feas_diagonalize hS.enum_of_matrix hν hS (fun i => symm_of_psd (primal i).psd)
    fun i => fits_primal (fit i) (primal i)) (by poly)

private theorem poly_drawn {z : ∀ i, Fin (n i) × Fin (f i) → ℤ} (hn : PolyU Γ n) (hf : PolyU Γ f) (hν : PolyU Γ ν)
    (hR : Poly Γ R) (hz : Poly Γ z) : Poly Γ fun i => drawn (ν i) (R i) (z i) := by
  have product : Poly Γ fun i => R i *ᵥ fun p => (z i p / 2 ^ (ν i / 4) : ℚ) := by poly
  poly [drawn]

theorem timed_drawV {w : Γ.ι → ℚ} (hn : PolyU Γ n) (hf : PolyU Γ f) (hν : PolyU Γ ν) (hw : Poly Γ w) (hR : Poly Γ R) :
    Brisk Γ (fun _ => ⊤) fun i => drawV (ν i) (w i) (R i) := by
  have entries : Brisk (Γ.all fun i => Fin (n i) × Fin (f i)) (fun _ => ⊤) fun p => sampleZ (w p.1) 0 (ν p.1) :=
    sampleZ.brisk (by poly) (by poly) (by poly)
  exact .bind (.tab (by poly) entries) (.step _ (poly_drawn hn.weaken hf.weaken hν.weaken hR.weaken .var))

end QL.P04
