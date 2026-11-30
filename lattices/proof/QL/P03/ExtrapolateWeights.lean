/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P03.Text.One.Reduction
import QL.Num.Special.Choose
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.NumberTheory.Harmonic.Bounds
import QL.Num.Logs.Basic
import QL.Num.Special.Stirling

/-! # Paper 3, Lemma 9.2, Definition 9.3 and (9.2): extrapolation weights -/

public section

namespace QL.P03

open Real
open scoped Nat

variable {J : ℕ}

/-! ## Power series on the unit circle -/

open MeasureTheory AddCircle in
/-- Parseval's identity for a power series with real coefficients whose sum has constant modulus on the unit circle. -/
private theorem parseval {β : ℕ → ℝ} {c : ℝ} (hs : Summable fun i => |β i|)
    (h : ∀ z : ℂ, ‖z‖ = 1 → ‖∑' i, β i * z ^ i‖ = c) : HasSum (fun i => β i ^ 2) (c ^ 2) := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  obtain ⟨f, hf⟩ : Summable fun i : ℕ => (β i : ℂ) • (fourier i : C(AddCircle (1 : ℝ), ℂ)) :=
    .of_norm (by simpa [norm_smul, fourier_norm] using hs)
  have value (x) : f x = ∑' i, β i * (toCircle x : ℂ) ^ i := by
    simpa [fourier_apply, toCircle_nsmul] using (hf.mapL (ContinuousMap.evalCLM ℂ x)).tsum_eq.symm
  have modulus (x) : ‖f x‖ = c := by rw [value, h _ (Circle.norm_coe _)]
  set F := ContinuousMap.toLp 2 haarAddCircle ℂ f
  have hF : HasSum (fun i : ℕ => (β i : ℂ) • fourierLp 2 i) F := by
    simpa only [map_smul] using hf.mapL (ContinuousMap.toLp 2 haarAddCircle ℂ)
  have coeff (n : ℕ) : inner ℂ (fourierLp 2 n) F = β n := by
    refine (hF.mapL (innerSL ℂ (fourierLp 2 n))).unique ?_
    convert hasSum_ite_eq n (β n : ℂ) with i
    rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.1 orthonormal_fourier]
    by_cases e : i = n <;> simp [e, eq_comm (a := n)]
  have coeff' (n : ℕ) : inner ℂ F (fourierLp 2 n) = β n := by rw [← inner_conj_symm, coeff, Complex.conj_ofReal]
  have normSq : inner ℂ F F = (c ^ 2 : ℝ) := by
    rw [ContinuousMap.inner_toLp]
    simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, modulus]
  have complex : HasSum (fun i => ((β i ^ 2 : ℝ) : ℂ)) ((c ^ 2 : ℝ) : ℂ) := by
    simpa only [innerSL_apply_apply, inner_smul_right, normSq, coeff', sq, Complex.ofReal_mul]
      using hF.mapL (innerSL ℂ F)
  exact_mod_cast complex

/-- Comparison of coefficients: a power series with real coefficients that vanishes on the unit circle is zero. -/
private theorem coeff_eq_zero {γ : ℕ → ℝ} (h : ∀ z : ℂ, ‖z‖ = 1 → HasSum (fun i => γ i * z ^ i) 0) (i : ℕ) :
    γ i = 0 := by
  have hs : Summable fun i => |γ i| := by simpa using (h 1 norm_one).summable.norm
  have total : HasSum (fun i => γ i ^ 2) (0 ^ 2) := parseval hs fun z hz => by rw [(h z hz).tsum_eq, norm_zero]
  have le : γ i ^ 2 ≤ 0 ^ 2 := le_hasSum total i fun _ _ => sq_nonneg _
  simpa using le

/-! ## The Blaschke product -/

/-- The finite Blaschke product `𝔅` with the zeros `w_j`. -/
private noncomputable def blaschke (w : Fin J → ℝ) (z : ℂ) : ℂ := ∏ j, (w j - z) / (1 - w j * z)

/-- The Taylor coefficients of `𝔅` at `0`. -/
private noncomputable def taylor (w : Fin J → ℝ) (i : ℕ) : ℂ := (i ! : ℂ)⁻¹ * iteratedDeriv i (blaschke w) 0

section
variable {w : Fin J → ℝ} (h0 : ∀ j, 0 < w j) (h1 : ∀ j, w j < 1) {z : ℂ}
include h0 h1

private theorem norm_mul_lt (hz : ‖z‖ = 1) (j) : ‖w j * z‖ < 1 := by simpa [hz, abs_of_pos (h0 j)] using h1 j

private theorem one_sub_ne (hz : ‖z‖ = 1) (j) : 1 - w j * z ≠ 0 :=
  sub_ne_zero.2 fun e => by simpa [← e] using norm_mul_lt h0 h1 hz j

/-- `|𝔅(z)| = 1` for `|z| = 1`. -/
private theorem norm_blaschke (hz : ‖z‖ = 1) : ‖blaschke w z‖ = 1 := by
  have unit : z * starRingEnd ℂ z = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  have factor (j) : 1 - w j * z = -z * starRingEnd ℂ (w j - z) := by
    rw [map_sub, Complex.conj_ofReal]
    linear_combination -unit
  rw [blaschke, norm_prod]
  refine Finset.prod_eq_one fun j _ => ?_
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.2 (one_sub_ne h0 h1 hz j))]
  rw [factor, norm_mul, norm_neg, hz, Complex.norm_conj, one_mul]

/-- `𝔅` is holomorphic in a neighborhood of the closed unit disk. -/
private theorem exists_differentiableOn : ∃ R > 1, DifferentiableOn ℂ (blaschke w) (Metric.ball 0 R) := by
  have near (j) : ∀ᶠ R in nhds 1, w j * R < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa using h1 j)
  obtain ⟨R, hR, lt⟩ : ∃ R > 1, ∀ j, w j * R < 1 := (Filter.eventually_all.2 near).exists_gt
  refine ⟨R, hR, .fun_finsetProd fun j _ => .fun_div (by fun_prop) (by fun_prop) fun y hy => ?_⟩
  have small : ‖w j * y‖ < 1 := by
    rw [norm_mul, Complex.norm_real, norm_of_nonneg (h0 j).le]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hy) (h0 j)).trans (lt j)
  exact sub_ne_zero.2 fun e => by simp [← e] at small

private theorem hasSum_taylor (hz : ‖z‖ = 1) : HasSum (fun i => taylor w i * z ^ i) (blaschke w z) := by
  obtain ⟨R, hR, hol⟩ := exists_differentiableOn h0 h1
  convert Complex.hasSum_taylorSeries_on_ball hol (mem_ball_zero_iff.2 (hz.trans_lt hR)) using 2 with i
  simp only [taylor, smul_eq_mul, sub_zero]
  ring

/-- The Taylor coefficients are real, as `𝔅` commutes with conjugation. -/
private theorem im_taylor (i : ℕ) : (taylor w i).im = 0 := by
  refine coeff_eq_zero (γ := fun i => (taylor w i).im) (fun z hz => ?_) i
  have symm : starRingEnd ℂ (blaschke w (starRingEnd ℂ z)) = blaschke w z := by simp [blaschke]
  have conj : HasSum (fun i => starRingEnd ℂ (taylor w i * starRingEnd ℂ z ^ i)) (blaschke w z) :=
    symm ▸ Complex.hasSum_conj'.2 (hasSum_taylor h0 h1 ((Complex.norm_conj z).trans hz))
  convert ((hasSum_taylor h0 h1 hz).sub conj).div_const (2 * Complex.I) using 2 with i
  · rw [map_mul, map_pow, Complex.conj_conj, ← sub_mul, Complex.sub_conj]
    push_cast
    field_simp
  · rw [sub_self, zero_div]

private theorem hasSum_re_taylor (hz : ‖z‖ = 1) :
    HasSum (fun i => ((taylor w i).re : ℂ) * z ^ i) (blaschke w z) := by
  convert hasSum_taylor h0 h1 hz using 3 with i
  exact Complex.ext rfl (im_taylor h0 h1 i).symm

end

section
open Filter Bornology Topology

private theorem one_sub_ne_iff {w z : ℂ} (h : w ≠ 0) : 1 - w * z ≠ 0 ↔ z ≠ w⁻¹ := by
  rw [sub_ne_zero, ne_comm, Ne, mul_comm, mul_eq_one_iff_eq_inv₀ h]

section
open Polynomial
variable {w a : Fin J → ℂ} {F : ℂ → ℂ} {P : ℂ[X]}

private theorem natDegree_prod_one_sub_le (s : Finset (Fin J)) : (∏ i ∈ s, (1 - C (w i) * X)).natDegree ≤ s.card := by
  have one (i) : (1 - C (w i) * X).natDegree ≤ 1 := by compute_degree
  simpa using (natDegree_prod_le ..).trans (Finset.sum_le_sum fun i _ => one i)

private theorem degree_sum_lt : (∑ j, C (a j) * ∏ i ∈ Finset.univ.erase j, (1 - C (w i) * X)).degree < J := by
  refine (degree_sum_le ..).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe _)).2 fun j _ => ?_)
  have card : (Finset.univ.erase j).card < J := by simpa using j.pos
  refine degree_le_natDegree.trans_lt (Nat.cast_lt.2 ?_)
  exact (natDegree_C_mul_le ..).trans_lt ((natDegree_prod_one_sub_le _).trans_lt card)

variable (h0 : ∀ j, w j ≠ 0) (hF : ∀ z, (∀ j, 1 - w j * z ≠ 0) → F z * ∏ j, (1 - w j * z) = P.eval z)
include h0 hF

/-- If the rational function vanishes at infinity, then its numerator has a degree below `J`. -/
private theorem degree_lt_of_tendsto (inf : Tendsto F (cobounded ℂ) (𝓝 0)) : P.degree < J := by
  by_contra! le
  have regular : ∀ᶠ z in cobounded ℂ, ∀ j, 1 - w j * z ≠ 0 :=
    eventually_all.2 fun j => (eventually_ne_cobounded _).mono fun _ => (one_sub_ne_iff (h0 j)).2
  have deg : (∏ i, (1 - C (w i) * X)).degree ≤ (J : WithBot ℕ) :=
    degree_le_of_natDegree_le ((natDegree_prod_one_sub_le _).trans_eq (Finset.card_fin J))
  have big : (∏ i, (1 - C (w i) * X)).eval =O[cobounded ℂ] P.eval := isBigO_cobounded_of_degree_le (deg.trans le)
  have small : P.eval =o[cobounded ℂ] (∏ i, (1 - C (w i) * X)).eval := by
    have mul := ((Asymptotics.isLittleO_one_iff ℂ).2 inf).mul_isBigO
      (Asymptotics.isBigO_refl (fun z => ∏ j, (1 - w j * z)) _)
    exact mul.congr' (regular.mono hF) (.of_forall fun z => by simp [eval_prod])
  refine Asymptotics.isLittleO_irrefl (regular.mono fun z hz => ?_).frequently (big.trans_isLittleO small)
  simpa [eval_prod, Finset.prod_eq_zero_iff] using hz

/-- The value of the numerator at a pole. -/
private theorem eval_pole (inj : Function.Injective w) {j : Fin J}
    (res : Tendsto (fun z => (1 - w j * z) * F z) (𝓝[≠] (w j)⁻¹) (𝓝 (a j))) :
    a j * ∏ i ∈ Finset.univ.erase j, (1 - w i * (w j)⁻¹) = P.eval (w j)⁻¹ := by
  have regular : ∀ᶠ z in 𝓝[≠] (w j)⁻¹, ∀ i, 1 - w i * z ≠ 0 := eventually_all.2 fun i => by
    simp only [one_sub_ne_iff (h0 i)]
    obtain rfl | ne := eq_or_ne j i
    · exact self_mem_nhdsWithin
    · exact (eventually_ne_nhds ((inv_injective.comp inj).ne ne)).filter_mono nhdsWithin_le_nhds
  have cont : Continuous fun z => ∏ i ∈ Finset.univ.erase j, (1 - w i * z) := by fun_prop
  refine tendsto_nhds_unique (l := 𝓝[≠] (w j)⁻¹) ?_ (P.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  refine (res.mul (cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).congr' (regular.mono fun z hz => ?_)
  beta_reduce
  rw [← hF z hz, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  ring

/-- Partial fractions: a rational function `F` with simple poles at the points `1 / w_j` that vanishes at infinity is
`∑ a_j / (1 - w_j z)`, where `a_j` is the limit of `(1 - w_j z) F(z)` at `1 / w_j`. -/
private theorem partial_fractions (inj : Function.Injective w) (inf : Tendsto F (cobounded ℂ) (𝓝 0))
    (res : ∀ j, Tendsto (fun z => (1 - w j * z) * F z) (𝓝[≠] (w j)⁻¹) (𝓝 (a j))) {z : ℂ} (hz : ∀ j, 1 - w j * z ≠ 0) :
    F z = ∑ j, a j * (1 - w j * z)⁻¹ := by
  have eval_sum (z) : (∑ j, C (a j) * ∏ i ∈ Finset.univ.erase j, (1 - C (w i) * X)).eval z =
      ∑ j, a j * ∏ i ∈ Finset.univ.erase j, (1 - w i * z) := by simp [eval_finsetSum, eval_prod]
  have numerator : ∑ j, C (a j) * ∏ i ∈ Finset.univ.erase j, (1 - C (w i) * X) = P := by
    refine eq_of_degrees_lt_of_eval_index_eq Finset.univ (v := fun j => (w j)⁻¹) (inv_injective.comp inj).injOn
      (by simpa using degree_sum_lt) (by simpa using degree_lt_of_tendsto h0 hF inf) fun j _ => ?_
    rw [eval_sum, ← eval_pole h0 hF inj (res j), Finset.sum_eq_single j (fun i _ ne => ?_) (by simp)]
    rw [Finset.prod_eq_zero (i := j) (by simpa using ne.symm) (by simp [h0 j]), mul_zero]
  rw [← mul_left_inj' (Finset.prod_ne_zero_iff.2 fun j _ => hz j), hF z hz, ← numerator, eval_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_assoc, inv_mul_cancel_left₀ (hz j)]

end

variable {w : Fin J → ℝ}

/-- `𝔅(0) = ε` -/
private theorem blaschke_zero : blaschke w 0 = ∏ j, (w j : ℂ) := by simp [blaschke]

/-- `𝔅(z) → 1 / ε` as `z → ∞`. -/
private theorem tendsto_blaschke (h0 : ∀ j, (w j : ℂ) ≠ 0) :
    Tendsto (blaschke w) (cobounded ℂ) (𝓝 (∏ j, (w j : ℂ))⁻¹) := by
  rw [← Finset.prod_inv_distrib]
  refine tendsto_finsetProd _ fun j _ => ?_
  have lim : Tendsto (fun z : ℂ => (w j * z⁻¹ - 1) / (z⁻¹ - w j)) (cobounded ℂ) (𝓝 ((w j * 0 - 1) / (0 - w j))) :=
    ((tendsto_inv₀_cobounded.const_mul _).sub_const 1).div (tendsto_inv₀_cobounded.sub_const _) (by simpa using h0 j)
  rw [mul_zero, zero_sub, zero_sub, neg_div_neg_eq, one_div] at lim
  refine lim.congr' ((eventually_ne_cobounded 0).mono fun z hz => ?_)
  rw [← mul_div_mul_right _ _ hz, sub_mul, sub_mul, mul_assoc, inv_mul_cancel₀ hz, mul_one, one_mul]

/-- `α_j = -ε (w_j - 1 / w_j) ∏_(i ≠ j) (w_i - 1 / w_j) / (1 - w_i / w_j)` -/
private theorem weight_eq (inj : Function.Injective fun j => (w j : ℂ)) (h0 : ∀ j, (w j : ℂ) ≠ 0) (j) :
    ((weight w j : ℝ) : ℂ) = -((∏ i, (w i : ℂ)) * ((w j - (w j : ℂ)⁻¹) *
      ∏ i ∈ Finset.univ.erase j, (w i - (w j : ℂ)⁻¹) / (1 - w i * (w j : ℂ)⁻¹))) := by
  have ne : (w j : ℂ) ≠ 0 := h0 j
  rw [weight, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← neg_mul]
  push_cast
  congr 1
  · field
  · refine Finset.prod_congr rfl fun i hi => ?_
    have sub_ne : (w i : ℂ) - w j ≠ 0 := sub_ne_zero.2 (inj.ne (Finset.ne_of_mem_erase hi))
    have sub_ne' : (w j : ℂ) - w i ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
    field

/-- `(1 - w_j z) (1 - ε 𝔅(z)) → α_j` as `z → 1 / w_j`. -/
private theorem tendsto_weight (inj : Function.Injective fun j => (w j : ℂ)) (h0 : ∀ j, (w j : ℂ) ≠ 0) (j) :
    Tendsto (fun z => (1 - w j * z) * (1 - (∏ i, (w i : ℂ)) * blaschke w z)) (𝓝[≠] (w j : ℂ)⁻¹)
      (𝓝 (weight w j : ℝ)) := by
  have regular (i) (hi : i ∈ Finset.univ.erase j) : 1 - w i * (w j : ℂ)⁻¹ ≠ 0 :=
    (one_sub_ne_iff (h0 i)).2 ((inv_injective.comp inj).ne (Finset.ne_of_mem_erase hi).symm)
  have rest : ContinuousAt (fun z : ℂ => ∏ i ∈ Finset.univ.erase j, (w i - z) / (1 - w i * z)) (w j : ℂ)⁻¹ :=
    tendsto_finsetProd _ fun i hi => ContinuousAt.div (by fun_prop) (by fun_prop) (regular i hi)
  have cont : ContinuousAt (fun z : ℂ => (1 - w j * z) - (∏ i, (w i : ℂ)) * ((w j - z) *
      ∏ i ∈ Finset.univ.erase j, (w i - z) / (1 - w i * z))) (w j : ℂ)⁻¹ := by fun_prop
  rw [ContinuousAt, mul_inv_cancel₀ (h0 j), sub_self, zero_sub, ← weight_eq inj h0] at cont
  refine (cont.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun z hz => ?_)
  have ne : 1 - w j * z ≠ 0 := (one_sub_ne_iff (h0 j)).2 hz
  beta_reduce
  rw [blaschke, ← Finset.mul_prod_erase _ (fun i => (w i - z) / (1 - w i * z)) (Finset.mem_univ j)]
  field_simp

/-- The rational function `1 - ε 𝔅(z)` vanishes at infinity, where `ε = 𝔅(0)`. -/
private theorem tendsto_one_sub (h0 : ∀ j, (w j : ℂ) ≠ 0) :
    Tendsto (fun z => 1 - blaschke w 0 * blaschke w z) (cobounded ℂ) (𝓝 0) := by
  simpa [blaschke_zero, Finset.prod_ne_zero_iff.2 fun j _ => h0 j] using
    ((tendsto_blaschke h0).const_mul (∏ j, (w j : ℂ))).const_sub 1

/-- `1 - ε 𝔅(z) = ∑ α_j / (1 - w_j z)` -/
private theorem one_sub_mul_blaschke (inj : Function.Injective fun j => (w j : ℂ)) (h0 : ∀ j, (w j : ℂ) ≠ 0) {z : ℂ}
    (hz : ∀ j, 1 - w j * z ≠ 0) : 1 - (∏ j, (w j : ℂ)) * blaschke w z = ∑ j, weight w j * (1 - w j * z)⁻¹ := by
  refine partial_fractions h0 (F := fun z => 1 - (∏ j, (w j : ℂ)) * blaschke w z)
    (P := ∏ j, (1 - .C (w j : ℂ) * .X) - .C (∏ j, (w j : ℂ)) * ∏ j, (.C (w j : ℂ) - .X)) (fun z hz => ?_) inj ?_
    (tendsto_weight inj h0) hz
  · rw [blaschke, Finset.prod_div_distrib, sub_mul, mul_assoc,
      div_mul_cancel₀ _ (Finset.prod_ne_zero_iff.2 fun j _ => hz j)]
    simp [Polynomial.eval_prod]
  · exact blaschke_zero (w := w) ▸ tendsto_one_sub h0

end

/-- PAPER. P03 Lemma 9.2 but for the last assertion, with Equation 9.1; indices `j` from 0. -/
theorem exists_moments {w : Fin J → ℝ} (mono : StrictMono w) (h0 : ∀ j, 0 < w j) (h1 : ∀ j, w j < 1) :
    ∃ β : ℕ → ℝ, HasSum (fun i => β i ^ 2) 1 ∧
      ∀ i, ∑ j, weight w j * w j ^ i = (if i = 0 then 1 else 0) - (∏ j, w j) * β i := by
  let β (i : ℕ) : ℝ := (taylor w i).re
  have summable : Summable fun i => |β i| := by simpa using (hasSum_re_taylor h0 h1 norm_one).summable.norm
  have modulus (z : ℂ) (hz : ‖z‖ = 1) : ‖∑' i, β i * z ^ i‖ = 1 := by
    rw [(hasSum_re_taylor h0 h1 hz).tsum_eq, norm_blaschke h0 h1 hz]
  refine ⟨β, by simpa using parseval summable modulus, fun i => sub_eq_zero.1 ?_⟩
  refine coeff_eq_zero (γ := fun i => ∑ j, weight w j * w j ^ i - ((if i = 0 then 1 else 0) - (∏ j, w j) * β i))
    (fun z hz => ?_) i
  have left : HasSum (fun i => ∑ j, weight w j * (w j * z) ^ i) (∑ j, weight w j * (1 - w j * z)⁻¹) :=
    hasSum_sum fun j _ => (hasSum_geometric_of_norm_lt_one (norm_mul_lt h0 h1 hz j)).mul_left _
  have right : HasSum (fun i => (if i = 0 then 1 else 0) - (∏ j, (w j : ℂ)) * (β i * z ^ i))
      (1 - (∏ j, (w j : ℂ)) * blaschke w z) := (hasSum_ite_eq 0 1).sub ((hasSum_re_taylor h0 h1 hz).mul_left _)
  rw [one_sub_mul_blaschke (Complex.ofReal_injective.comp mono.injective)
    (fun j => Complex.ofReal_ne_zero.2 (h0 j).ne') (one_sub_ne h0 h1 hz)] at right
  convert left.sub right using 2 with i
  · by_cases e : i = 0 <;> simp [e, add_mul, Finset.sum_mul, mul_pow, mul_assoc]
  · rw [sub_self]

/-! ## The nodes `w_j = (j r)²` -/

private theorem prod_erase_fin (g : ℕ → ℝ) (j : Fin J) :
    ∏ i ∈ Finset.univ.erase j, g i = ∏ i ∈ (Finset.range J).erase j, g i := by
  refine (Finset.prod_map _ Fin.valEmbedding g).symm.trans ?_
  rw [Finset.map_erase, Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rfl

private theorem prod_abs_sub (j d : ℕ) : ∏ i ∈ (Finset.range (j + 1 + d)).erase j, |(i : ℝ) - j| = j ! * d ! := by
  induction d with
  | zero =>
    rw [Finset.range_add_one, Finset.erase_insert (by simp), ← Finset.prod_range_add_one_eq_factorial,
      ← Finset.prod_range_reflect, Nat.cast_prod, Nat.factorial_zero, Nat.cast_one, mul_one]
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 hi)
    rw [show i + c + 1 - 1 - i = c by omega, abs_of_nonpos] <;> push_cast <;> linarith [i.cast_nonneg (α := ℝ)]
  | succ d ih =>
    rw [← add_assoc, Finset.range_add_one, Finset.erase_insert_of_ne (by omega), Finset.prod_insert (by simp), ih,
      abs_of_nonneg, Nat.factorial_succ] <;> push_cast <;> linarith [d.cast_nonneg (α := ℝ)]

private theorem prod_add_mul (a J : ℕ) : (∏ i ∈ Finset.range J, ((i : ℝ) + 1 + a)) * a ! = (J + a)! := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, add_right_comm J, Nat.factorial_succ]
    push_cast
    ring

/-- `∏_(i ≠ j) i² / (|i - j| (i + j)) = 2 (J!)² / ((J - j)! (J + j)!)`; here the indices begin at 0, so
that the printed `j` is `j + 1` and `J = j + 1 + d`. -/
private theorem prod_sq_div (j d : ℕ) : ∏ i ∈ (Finset.range (j + 1 + d)).erase j,
    (i + 1 : ℝ) ^ 2 / (|(i : ℝ) - j| * (i + 1 + (j + 1 : ℕ))) =
      (2 * (j + 1 + d)! ^ 2 / (d ! * (j + 1 + d + (j + 1))!) : ℝ) := by
  have mem : j ∈ Finset.range (j + 1 + d) := Finset.mem_range.2 (by omega)
  have squares : (j + 1 : ℝ) * ∏ i ∈ (Finset.range (j + 1 + d)).erase j, (i + 1 : ℝ) = (j + 1 + d)! := by
    rw [Finset.mul_prod_erase _ (fun i : ℕ => (i : ℝ) + 1) mem]
    simpa using prod_add_mul 0 (j + 1 + d)
  have sums : ((j + 1 + (j + 1 : ℕ) : ℝ) * ∏ i ∈ (Finset.range (j + 1 + d)).erase j, (i + 1 + (j + 1 : ℕ) : ℝ)) *
      (j + 1)! = (j + 1 + d + (j + 1))! := by
    rw [Finset.mul_prod_erase _ (fun i : ℕ => (i : ℝ) + 1 + (j + 1 : ℕ)) mem, prod_add_mul]
  calc _ = ((j + 1 + d)! ^ 2 / (j + 1) ^ 2 /
        (j ! * d ! * ((j + 1 + d + (j + 1))! / ((j + 1)! * (2 * (j + 1))))) : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow, prod_abs_sub, ← squares, ← sums]
        push_cast
        congr 2 <;> field
    _ = _ := by
        rw [j.factorial_succ]
        push_cast
        field

/-- PAPER. P03 Lemma 9.2, last assertion. -/
theorem abs_weight_le {r : ℝ} (h0 : 0 < J * r) (h1 : J * r < 1) (j : Fin J) :
    |weight (fun i : Fin J => (((i : ℕ) + 1) * r) ^ 2) j| ≤ 2 := by
  have hr : 0 < r := (pos_iff_pos_of_mul_pos h0).1 (Nat.cast_pos.2 j.pos)
  let w (i : Fin J) : ℝ := (((i : ℕ) + 1) * r) ^ 2
  have node (i : Fin J) : w i ≤ 1 :=
    pow_le_one₀ (by positivity) (le_trans (by gcongr; exact_mod_cast i.2) h1.le)
  have unit {x : ℝ} (lo : 0 ≤ x) (hi : x ≤ 1) : |1 - x| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
  have diff (i : Fin J) : w i - w j = ((i : ℕ) - (j : ℕ)) * (((i : ℕ) + 1 + ((j : ℕ) + 1 : ℕ)) * r ^ 2) := by
    simp only [w]
    push_cast
    ring
  obtain ⟨d, hd⟩ : ∃ d, J = j + 1 + d := Nat.exists_eq_add_of_le j.2
  have factorials : ((j + 1 + d)! : ℝ) ^ 2 ≤ d ! * (j + 1 + d + (j + 1))! := mod_cast Nat.factorial_sq_le (j + 1) d
  calc _ ≤ 1 * ∏ i ∈ Finset.univ.erase j, w i / |w i - w j| := by
        rw [weight, abs_mul, Finset.abs_prod]
        gcongr with i hi
        · exact unit (by positivity) (pow_le_one₀ (by positivity) (node j))
        rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _)]
        grw [unit (by positivity) ((mul_le_of_le_one_right (sq_nonneg _) (node j)).trans (node i)), mul_one]
    _ = ∏ i ∈ Finset.univ.erase j,
          ((i : ℕ) + 1 : ℝ) ^ 2 / (|((i : ℕ) : ℝ) - (j : ℕ)| * ((i : ℕ) + 1 + ((j : ℕ) + 1 : ℕ))) := by
        rw [one_mul]
        refine Finset.prod_congr rfl fun i hi => ?_
        have ne : |((i : ℕ) : ℝ) - (j : ℕ)| ≠ 0 := by simpa [sub_eq_zero, Fin.ext_iff] using hi
        rw [diff, abs_mul, abs_of_pos (a := _ * r ^ 2) (by positivity)]
        field
    _ = 2 * (j + 1 + d)! ^ 2 / (d ! * (j + 1 + d + (j + 1))!) := by
        rw [prod_erase_fin fun i => (i + 1 : ℝ) ^ 2 / (|(i : ℝ) - j| * (i + 1 + (j + 1 : ℕ))), ← prod_sq_div, ← hd]
    _ ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        gcongr

/-! ## The numbers of Definition 9.3 -/

theorem cast_alpha (j : Fin J) :
    (alpha J j : ℝ) = weight (fun i : Fin J => (((i : ℕ) + 1) * (1 / (2 * J) : ℝ)) ^ 2) j := by
  simp [alpha, weight, div_eq_mul_inv]

theorem alpha_ne_zero (j : Fin J) : alpha J j ≠ 0 := by
  have hJ : (0 : ℚ) < J := Nat.cast_pos.2 j.pos
  set w : Fin J → ℚ := fun i => (((i : ℕ) + 1) / (2 * J)) ^ 2
  have pos (i) : 0 < w i := by positivity
  have lt (i) : w i < 1 := by logs [w, ((i : ℕ) + 1) / (2 * J) ≤ (1 / 2 : ℚ)]
  have inj : Function.Injective w := fun i i' e => by
    rw [sq_eq_sq₀ (by positivity) (by positivity), div_left_inj' (by positivity), add_left_inj, Nat.cast_inj] at e
    exact Fin.ext e
  have mul_lt (i) : w i * w j < 1 := (mul_le_of_le_one_right (pos i).le (lt j).le).trans_lt (lt i)
  refine mul_ne_zero (sub_pos.2 (sq (w j) ▸ mul_lt j)).ne' (Finset.prod_ne_zero_iff.2 fun i hi => ?_)
  exact div_ne_zero (mul_pos (pos i) (sub_pos.2 (mul_lt i))).ne' (sub_ne_zero.2 (inj.ne (Finset.ne_of_mem_erase hi)))

@[sign] theorem epsJ_nonneg : (0 : ℝ) ≤ epsJ J := by
  unfold epsJ
  positivity

/-- `ε = ε_J` in Lemma 9.2, for `w_j = (j / 2J)²`. -/
theorem cast_epsJ : (epsJ J : ℝ) = ∏ i : Fin J, (((i : ℕ) + 1) * (1 / (2 * J) : ℝ)) ^ 2 := by
  rw [Finset.prod_pow, Finset.prod_mul_distrib, Fin.prod_univ_eq_prod_range fun i => (i : ℝ) + 1, epsJ,
    ← Finset.prod_range_add_one_eq_factorial]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow _ _ 2, ← pow_mul', one_div, inv_pow]
  push_cast
  rw [div_eq_mul_inv]

/-- `3/4 ≤ ϑ_j < 1` (P03, proof of Lemma A.2, the grid point). -/
theorem le_vartheta (j : Fin J) : 3 / 4 ≤ vartheta J j ∧ vartheta J j < 1 := by
  have quarter : ((j : ℕ) + 1 : ℚ) ^ 2 / (4 * J ^ 2) ≤ 1 / 4 := by logs
  exact ⟨by unfold vartheta; linarith, sub_lt_self _ (by positivity [j.pos])⟩

@[sign] theorem cJ_pos (hJ : 1 ≤ J) : 0 < cJ J := by
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  refine Finset.sum_pos (fun j _ => ?_) Finset.univ_nonempty
  exact div_pos (abs_pos.2 (alpha_ne_zero j)) (by positivity)

private theorem abs_alpha_le (j : Fin J) : |alpha J j| ≤ 2 := by
  have hJ : (0 : ℝ) < J := Nat.cast_pos.2 j.pos
  have real : |(alpha J j : ℝ)| ≤ 2 := by
    rw [cast_alpha]
    exact abs_weight_le (by positivity) (by field_simp; norm_num) j
  exact_mod_cast real

private theorem cJ_le_harmonic : cJ J ≤ 2 * harmonic J := by
  rw [harmonic, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  push_cast
  grw [div_eq_mul_inv, abs_alpha_le]

/-- PAPER. P03 Definition 9.3, last sentence: `C_J ≤ 2 (1 + ln J)`. -/
theorem cJ_le (_hJ : 1 ≤ J) : (cJ J : ℝ) ≤ 2 * (1 + log J) := by
  grw [← harmonic_le_one_add_log]
  exact_mod_cast cJ_le_harmonic

/-- `C_J ≤ 2 J` (P03, proof of Proposition 11.4, last step). -/
theorem cJ_le_two_mul : cJ J ≤ 2 * J := by
  grw [cJ_le_harmonic, harmonic, Finset.sum_le_card_nsmul _ _ 1 fun i _ => inv_le_one_of_one_le₀ (by simp)]
  simp

/-- PAPER. P03 Equation 9.2. -/
theorem epsJ_bounds (hJ : 1 ≤ J) :
    ((2 * exp 1) ^ (2 * J))⁻¹ ≤ epsJ J ∧ epsJ J ≤ exp 1 ^ 2 * J * ((2 * exp 1) ^ (2 * J))⁻¹ := by
  have lower : (J / exp 1) ^ J ≤ J ! := div_exp_pow_le_factorial J
  have upper : J ! ≤ exp 1 * √J * (J / exp 1) ^ J := factorial_le_stirling hJ
  have quotient : ((J / exp 1) ^ J) ^ 2 / (2 * J) ^ (2 * J) = ((2 * exp 1) ^ (2 * J))⁻¹ := by
    have J_ne : (J : ℝ) ≠ 0 := by positivity
    rw [← pow_mul', ← div_pow, ← inv_pow]
    congr 1
    field
  rw [← quotient, epsJ]
  push_cast
  constructor
  · grw [lower]
  · grw [upper, mul_pow, mul_pow, sq_sqrt (by positivity), mul_div_assoc]

end QL.P03
