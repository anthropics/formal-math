/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.Tree.Enc
import QL.P03.Quotient.Run
import QL.P03.Extrapolate.Decode
import QL.P03.Quotient.Frame
import QL.Algo.Lattice.LLL
import QL.Lattice.Filtration.Below
import QL.P03.Quotient.Params
public import QLStatement.P03.Lemmas.Runs
import QL.Num.Logs.Basic
import QL.Text.Alg.Value.Det
import QL.Prob.Distance.Scheffe
import QL.Lattice.Gauss.Op.Modulo
import QL.Lattice.Euclid.Flag.Basic
import QL.LinAlg.Matrix.Inverse
public import QL.Lattice.ReverseMinkowski.RS24

/-! # Paper 3, Remark 10.5: sublattices of small normalized determinant -/

public section

namespace QL.P03

open P02 Euclid Real MeasureTheory Alg Matrix

variable {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} {τ2 δ H2 τ : ℝ} {L : Submodule ℤ (Vec (Fin n))}

/-! ## A run with exact values -/

/-- PAPER. P03 Algorithm 8.7, the text after it: with exact arithmetic there is an answer with the properties of Fact
1.1 (a), a Siegel-reduced basis; that LLL reduction ends is `LLL.text_real`. -/
theorem exists_lllAns (hd : Data B τ2) (ψ : Rep ℝ n) : ∃ U', lllAns B τ2 ψ U' := by
  by_cases h : ψ.Valid
  swap
  · exact ⟨1, fun h' => (h h').elim⟩
  have pd : (ψ.G B τ2).PosDef := Rep.posDef_G hd h
  have bound (i) : gsSq (ψ.G B τ2) i ≤ maxGramSchmidtNorm (Sp.c (ψ.G B τ2)) ^ 2 := by
    rw [← Sp.normSq_gs pd]
    gcongr
    exact norm_gramSchmidtVector_le_maxGramSchmidtNorm _ i
  let _ := Enc.unread ℝ
  obtain ⟨⟨U, out⟩, sure⟩ := LLL.text_real (S := noInterface) (ans := ⊤) pd
  obtain ⟨hU, red, le⟩ := sure U out
  have gram : (ψ.change Uᵀ).G B τ2 = rowsGram (ψ.G B τ2) U := (Rep.gram_change Uᵀ).trans (rowsGram_eq ..).symm
  exact ⟨Uᵀ, lllAns_of_isLLL hd h (by rwa [det_transpose]) (gram ▸ red) (gram ▸ le _ bound)⟩

/-- With real numbers, one of the two alternatives of step 5 is open. -/
theorem exists_chooseAns (hd : Data B τ2) (hδ : Range n δ) (q : (chooseSig ℝ n).Query) : ∃ o, chooseAns B τ2 δ q o := by
  by_cases h : chooseAns B τ2 δ q none
  · exact ⟨_, h⟩
  obtain ⟨x, hx⟩ := not_forall.1 h
  have θ_pos : 0 < re (theta n δ) := hδ.re_theta_pos
  have x_pos : 0 < ‖x‖ := by
    refine norm_pos_iff.2 ?_
    rintro rfl
    simp at hx
  have τ_pos : 0 < √τ2 := sqrt_pos.2 hd.pos
  have zeta_eq : q.1.zeta B τ2 ((0.7 / ‖x‖ / √τ2) • Sp.co x) = (0.7 / ‖x‖) • x := by
    change Sp.of _ (√τ2 • (0.7 / ‖x‖ / √τ2) • Sp.co x) = _
    rw [smul_smul, mul_div_cancel₀ _ τ_pos.ne', map_smul, Sp.of_co]
  have norm_eq : ‖(0.7 / ‖x‖) • x‖ = 0.7 := by
    rw [norm_smul, norm_of_nonneg (by positivity), div_mul_cancel₀ _ x_pos.ne']
  refine ⟨some ((0.7 / ‖x‖ / √τ2) • Sp.co x), ?_⟩
  simp only [chooseAns, Option.elim, zeta_eq, norm_eq]
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [map_smul, norm_smul, norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_lt_iff₀ x_pos]
  nlinarith [mul_pos θ_pos x_pos]

/-- The exact value is an accurate estimate. -/
private theorem exists_accurate (hd : Data B τ2) (hp : Range n δ) (a : Vec (Fin n) → ℝ) {q : (estSig ℝ n).Query}
    (valid : q.1.Valid) : ∃ x, accurate B τ2 δ a q x := by
  have pd : (q.1.G B τ2).PosDef := Rep.posDef_G hd valid
  refine ⟨(q.1.G B τ2)⁻¹ *ᵥ Sp.co (grd (q.1.acc B τ2 a) (q.1.zeta B τ2 q.2)),
    le_trans (le_of_eq ?_) (div_nonneg hp.re_theta_pos.le (by positivity))⟩
  rw [norm_eq_zero, sub_eq_zero]
  change Sp.of _ (q.1.G B τ2 *ᵥ (q.1.G B τ2)⁻¹ *ᵥ _) = _
  rw [mulVec_inv_cancel _ pd.isUnit_det, Sp.of_co]

/-- There is a run of Algorithm 8.7 with accurate estimates (the exact values). -/
theorem exists_out_reduce [Enc ℝ] (hd : Data B τ2) (hp : Params n δ H2) (hn : 0 < n) (a : Vec (Fin n) → ℝ) :
    ∃ o, (reduce B τ2 δ H2 hn).Out (goodAns B τ2 δ a) o := by
  have events : (reduce B τ2 δ H2 hn).events (.on (goodAns B τ2 δ a)) ≤
      (reduce B τ2 δ H2 hn).events (.on (anyAns B τ2 δ)) :=
    wp_mono_laws (fun q μ hμ x hx => goodAns_le q x (hμ x hx)) le_rfl le_rfl
  have finite := ne_top_of_le_ne_top (by finiteness) (events.trans (reduce_events hd hp))
  refine exists_out_on one_ne_zero (fun q hq => ?_) finite
  have ok := reduce_asks q hq
  obtain (ψ | q) | q := q
  · exact exists_lllAns hd ψ
  · exact exists_chooseAns hd hp.toRange q
  · exact exists_accurate hd hp.toRange a (ok.1.inStep3.mono goodAns_le).valid

/-! ## The distance from the uniform distribution -/

/-- [MR07, Lemma 4.1]; its hypothesis `τ ≥ η_ε(L)` is written out. -/
theorem tv_le_of_gaussianMass_le (hL : IsFullRankLattice L) {τ ε : ℝ} (hτ : 0 < τ)
    (hε : gaussianMass τ⁻¹ ((dual L : Set (Vec (Fin n))) \ {0}) ≤ ε) :
    ((gaussianMeasure (Vec (Fin n)) τ).map (pr L)).totalVariation (haar L) ≤ ε / 2 := by
  obtain ⟨_, _⟩ := hL.isZLattice
  grw [← hε]
  simpa using tv_gaussianMeasure_map_pr_le (L := L) hτ 0

/-- The indicator function of the set where the density of `ν_τ mod L` exceeds one has the advantage `δ`. -/
private theorem adv_indicator (hL : IsFullRankLattice L) (hτ : 0 < τ) :
    IsAcceptOn L ({z | 1 < wrapped L τ z}.indicator 1) ∧
    adv L ({z | 1 < wrapped L τ z}.indicator 1) τ = ((gaussianMeasure (Vec (Fin n)) τ).map (pr L)).totalVariation
      (haar L) := by
  obtain ⟨_, _⟩ := hL.isZLattice
  have meas : Measurable (wrapped L τ) := (hL.continuous_wrapped hτ).measurable
  have meas_out : Measurable fun t : Torus L => wrapped L τ t.out := periodic_wrapped.measurable_out meas
  have set : MeasurableSet {z | 1 < wrapped L τ z} := measurableSet_lt measurable_const meas
  have set_out : MeasurableSet {t : Torus L | 1 < wrapped L τ t.out} := measurableSet_lt measurable_const meas_out
  refine ⟨isAcceptOn_indicator set fun y hy x => by simp only [Set.mem_ofPred_eq, periodic_wrapped y hy], ?_⟩
  rw [← abs_of_nonneg (Measure.tv_nonneg ..),
    Measure.tv_eq_of_densities (q := 1) (hL.map_pr_gaussianMeasure hτ) (by simp)
    set_out (fun _ hz => le_of_lt hz) fun _ hz => le_of_not_gt hz, adv, mean,
    integral_indicator_one set, integral_indicator_one set, ← hL.map_pr_unif,
    map_measureReal_apply measurable_pr set_out, map_measureReal_apply measurable_pr set_out]
  simp only [Set.preimage_ofPred_eq, periodic_wrapped.out]

/-- In dimension `0` the distance vanishes. -/
private theorem dim_pos (hL : IsFullRankLattice L)
    (h : 0 < ((gaussianMeasure (Vec (Fin n)) τ).map (pr L)).totalVariation (haar L)) :
    0 < n := by
  obtain ⟨_, _⟩ := hL.isZLattice
  refine Nat.pos_of_ne_zero ?_
  rintro rfl
  have : Subsingleton (Torus L) := QuotientAddGroup.mk_surjective.subsingleton
  refine h.not_ge (Measure.tv_le_of_real_le _ _ fun A _ => ?_)
  induction A using Subsingleton.set_cases <;> simp

/-! ## The remark -/

/-- The least positive integer `J` with (10.1) is `O(log (2n / δ))`, by (9.2). -/
private theorem exists_least_fineJ (hp : Range n δ) {m : ℕ} (hm : m ≤ mbar n δ) :
    ∃ J : ℕ, IsLeast {J | FineJ J (theta n δ) m} J ∧ J ≤ 8 * ell n δ + 1 := by
  classical
  have ceil : FineJ ⌈8 * ell n δ⌉₊ (theta n δ) m := (hp.fineJ_of_le (Nat.le_ceil _)).mono hm
  have ex : ∃ J, FineJ J (theta n δ) m := ⟨_, ceil⟩
  refine ⟨Nat.find ex, Nat.isLeast_find ex, (Nat.cast_le.2 (Nat.find_min' ex ceil)).trans ?_⟩
  exact (Nat.ceil_lt_add_one (by linarith [hp.le_ell])).le

/-- `H ≤ 18 ℓ` for `π H² = ln (8n / δ)`. -/
private theorem sqrt_le_ell (hp : Range n δ) : √(log (8 * n / δ) / π) ≤ 18 * ell n δ := by
  have lower : 0.69 ≤ ell n δ := hp.le_ell
  have height : log (8 * n / δ) ≤ 4 * ell n δ := by linarith [hp.log_eight_mul, log_two_lt_d9]
  refine sqrt_le_iff.2 ⟨by positivity, (div_le_iff₀ pi_pos).2 (height.trans ?_)⟩
  nlinarith [pi_gt_three]

/-- For a system of gradients, Corollary 10.4 and (Domination) bound the determinant of `L'`. -/
private theorem nd_le_of_system (hd : Data B τ2) (hp : Range n δ) {a} (ha : IsAcceptOn (latK B) a) {x : Pre ℝ n}
    (v : x.1.Valid) (sys : x.IsSystem B τ2 δ a) (len : x.2.length ≤ mbar n δ) :
    normalizedDet (x.1.sub B) ≤ 18 * ell n δ / √τ2 := by
  have pd : (x.1.G B τ2).PosDef := Rep.posDef_G hd v
  have hk : Module.finrank ℝ (x.1.V B τ2) = x.1.k := Sp.finrank_eq
  have basis : IsBasis (x.1.d B) (x.1.sub B) := ⟨Rep.linearIndependent_d hd v, rfl⟩
  obtain ⟨J, ⟨fine, -⟩, hJ⟩ := exists_least_fineJ hp len
  obtain ⟨smooth, -⟩ := covol_le_of_system (x.1.pos.trans_eq hk.symm) (Sp.spans_c pd) sys hp.theta_pos
    (Sp.dual_c pd ▸ Rep.isAcceptOn_acc v ha) fine
  have dominated : (√τ2 * normalizedDet (x.1.sub B)) ^ x.1.k ≤ 1.0002 * (√2 * J) ^ x.1.k := by
    have det_le := (Rep.domination hd v).2.trans smooth
    rwa [hk, ← basis.isLat.nd_pow, basis.latticeRank_eq, ← mul_pow] at det_le
  have J_le : (J : ℝ) ≤ 10 * ell n δ := by linarith [hp.le_ell]
  have root : √τ2 * normalizedDet (x.1.sub B) ≤ 1.0002 * (√2 * J) := by
    refine le_of_pow_le_pow_left₀ x.1.pos.ne' (by positivity) (dominated.trans ?_)
    rw [mul_pow 1.0002]
    gcongr
    exact le_self_pow₀ (by norm_num) x.1.pos.ne'
  have constant : 1.0002 * (√2 * 10) ≤ 18 := by interval
  rw [le_div_iff₀' (sqrt_pos.2 hd.pos)]
  calc _ ≤ 1.0002 * (√2 * (10 * ell n δ)) := by grw [root, J_le]
    _ = 1.0002 * (√2 * 10) * ell n δ := by ring
    _ ≤ _ := by grw [constant]; linarith [hp.le_ell]

/-- A lattice of rank `n` is given by a basis matrix. -/
private theorem exists_data (hL : IsFullRankLattice L) (hτ : 0 < τ) : ∃ B, latK B = L ∧ Data B (τ ^ 2) := by
  obtain ⟨b, hb⟩ : ∃ b : Fin n → _, IsBasis b L := by
    have basis := exists_isBasis hL.isLattice
    rwa [hL.rk_eq, finrank_euclideanSpace_fin] at basis
  have cols : LinearIndependent ℝ (of fun i j => b j i).col :=
    hb.indep.map' (WithLp.linearEquiv 2 ℝ _).toLinearMap (LinearEquiv.ker _)
  exact ⟨of fun i j => b j i, hb.spannedLattice_eq,
    (isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1 cols), by positivity⟩

/-- PAPER. P03 Remark 10.5, first sentence. -/
theorem exists_dense :
    ∃ C : ℝ, ∀ (n : ℕ) (L : Submodule ℤ (Vec (Fin n))) (τ δ : ℝ), IsFullRankLattice L → 0 < τ → 0 < δ →
    ((gaussianMeasure (Vec (Fin n)) τ).map (pr L)).totalVariation (haar L) = δ →
      ∃ L' ≤ dual L, 1 ≤ latticeRank L' ∧ normalizedDet L' ≤ C * log (2 * n / δ) / τ := by
  refine ⟨18, fun n L τ δ hL hτ hδ e => ?_⟩
  obtain ⟨_, _⟩ := hL.isZLattice
  obtain ⟨a, ha, hadv⟩ : ∃ a, IsAcceptOn L a ∧ adv L a τ = δ := ⟨_, e ▸ adv_indicator hL hτ⟩
  have hn : 0 < n := dim_pos hL (e ▸ hδ)
  have threshold : π * (log (8 * n / δ) / π) = log (8 * n / δ) := mul_div_cancel₀ _ pi_ne_zero
  have hp : Params n δ (log (8 * n / δ) / π) :=
    ⟨⟨hn, hδ, e ▸ Measure.tv_le_one _ _⟩, by simp [threshold], by simp [threshold]⟩
  obtain ⟨B, rfl, hd⟩ := exists_data hL hτ
  have eτ : √(re (τ ^ 2)) = τ := sqrt_sq hτ.le
  let _ := Enc.unread ℝ
  obtain ⟨o, ho⟩ := exists_out_reduce hd hp hn a
  have good := reduce_good hd hp ha (eτ.symm ▸ hadv.ge) o ho
  obtain _ | d | x := o
  · exact good.elim
  · obtain ⟨mem, ne, lt⟩ := good
    refine ⟨ℤ ∙ vecK d, (Submodule.span_singleton_le_iff_mem _ _).2 mem, (latticeRank_span_singleton ne).ge, ?_⟩
    rw [nd_span_singleton ne]
    refine lt.le.trans ?_
    rw [eτ]
    gcongr
    exact sqrt_le_ell hp.toRange
  · obtain ⟨⟨g, rep⟩, -, sys, len⟩ := good
    have v : x.1.Valid := rep.valid
    have hr : latticeRank (x.1.sub B) = x.1.k := (isBasis_spannedLattice (Rep.linearIndependent_d hd v)).latticeRank_eq
    refine ⟨x.1.sub B, rep.sub.ge.trans g.sat.le, hr ▸ x.1.pos, ?_⟩
    simpa only [sqrt_sq hτ.le, ell] using nd_le_of_system hd hp.toRange ha v sys len.le

/-! ## The last sentence of the remark -/

/-- PAPER. P03 Remark 10.5, last sentence: the stronger bound, by [RS24, Theorem 1.3, item 1] and [MR07, Lemma 4.1]. -/
theorem exists_dense_sharp :
    ∃ C : ℝ, ∀ (n : ℕ) (L : Submodule ℤ (Vec (Fin n))) (τ δ : ℝ), IsFullRankLattice L → 0 < τ → 0 < δ →
    ((gaussianMeasure (Vec (Fin n)) τ).map (pr L)).totalVariation (haar L) = δ →
      ∃ L' ≤ dual L, 1 ≤ latticeRank L' ∧ normalizedDet L' ≤ C * (log (2 * n) + √(log (1 / δ))) / τ := by
  refine ⟨30, fun n L τ δ hL hτ hδ e => ?_⟩
  obtain ⟨_, _⟩ := hL.isZLattice
  have lattice : IsDiscreteLattice (dual L) := hL.dual.isLattice
  have rank : latticeRank (dual L) = n := hL.dual.rk_eq.trans finrank_euclideanSpace_fin
  have hn : 0 < n := dim_pos hL (e ▸ hδ)
  have log_n : 0 ≤ log n := log_nonneg (mod_cast hn)
  have t_le : 10 * (log n + 2) ≤ 30 * log (2 * n) := by
    rw [log_mul two_ne_zero (by positivity)]
    linarith [log_two_gt_d9]
  set s := √(log (1 / δ))
  have s_nonneg : 0 ≤ s := sqrt_nonneg _
  have s_sq : s ^ 2 = log (1 / δ) := sq_sqrt (log_nonneg ((one_le_div hδ).2 (e ▸ Measure.tv_le_one _ _)))
  by_contra! sparse
  have stable : ENNReal.ofReal (30 * (log (2 * n) + s) / τ) ≤ extendedMinNormalizedDet (dual L) := by
    refine le_iInf₂ fun W hW => ENNReal.ofReal_le_ofReal (sparse W hW.1 ?_).le
    exact Nat.one_le_iff_ne_zero.2 ((lattice.mono hW.1).rk_eq_zero_iff.not.2 hW.2)
  have narrow : τ⁻¹ ≤ 30 * (log (2 * n) + s) / τ / (10 * (log (latticeRank (dual L)) + 2)) := by
    rw [rank, div_right_comm, le_div_iff₀ hτ, inv_mul_cancel₀ hτ.ne', one_le_div (by positivity)]
    linarith
  have nonzero : dual L ≠ ⊥ := lattice.rk_eq_zero_iff.not.1 (by omega)
  have mass := RS24.rhoSet_le_of_le_ndMin lattice nonzero (div_pos (by linarith) hτ) stable (inv_pos.2 hτ) narrow
  rw [rank, ← div_pow, div_inv_eq_mul, div_mul_cancel₀ _ hτ.ne'] at mass
  have small : exp (-π * ((30 * (log (2 * n) + s)) ^ 2 - (10 * (log n + 2)) ^ 2)) ≤ δ := by
    have gap : s ^ 2 ≤ (30 * (log (2 * n) + s)) ^ 2 - (10 * (log n + 2)) ^ 2 := by nlinarith
    calc _ ≤ exp (-s ^ 2) := exp_le_exp.2 (by nlinarith [pi_gt_three, sq_nonneg s])
      _ = δ := by rw [s_sq, one_div, log_inv, neg_neg, exp_log hδ]
  linarith [tv_le_of_gaussianMass_le hL hτ mass]

end QL.P03
