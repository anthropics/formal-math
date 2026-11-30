/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P03.Quotient.Gradient
import QL.P03.ExtrapolateWeights
import QL.Num.Logs.Basic
public import QLStatement.P03.Lemmas.Notions
import QL.Prob.Measure.Density
import QL.Analysis.Measure.Inequalities
import QL.Analysis.Measure.Integrable
import QL.Analysis.Fourier.Graded
public import QL.Gauss.Continuous.Hermite

/-! # Paper 3, Section 9: the Hermite expansion, extrapolation of central differences -/

public section

namespace QL.P03

open Euclid MeasureTheory ProbabilityTheory Real
open scoped InnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  {F : V → ℝ} {b : ℝ} {J m : ℕ}

/-! ## The Hermite expansion -/

section
open Hermite HilbertBasis Submodule

variable [BorelSpace V]

/-- If `v ∼ ν`, then `√(2π) v` is standard normal. -/
private theorem stdCoords {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ V) :
    StdCoords (gaussianMeasure V 1) fun j => √(2 * π) • b j where
  mean := integral_odd fun _ => rfl
  top := by
    rw [← (b.toBasis.isUnitSMul fun _ => IsUnit.mk0 √(2 * π) (by positivity)).span_eq]
    congr 2
    ext j
    simp only [Module.Basis.isUnitSMul_apply, OrthonormalBasis.coe_toBasis]
  law := by
    refine ⟨by fun_prop, ?_⟩
    rw [gaussianMeasure, stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)]
    convert Measure.map_id
    ext x j
    simp only [Function.comp, inner_smul_left, inner_smul_right, b.orthonormal.inner_right_fintype]
    simp [field]

private theorem memLp_of_le (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) : MemLp F 2 (gaussianMeasure V 1) :=
  .of_bound hF.aestronglyMeasurable b (ae_of_all _ hb)

private theorem memLp_inner (g : V) : MemLp (fun v => ⟪g, v⟫_ℝ) 2 (gaussianMeasure V 1) :=
  IsGaussian.memLp_dual _ (innerSL ℝ g) 2 ENNReal.ofNat_ne_top

/-- A linear form as an element of `L²(ν)`. -/
private noncomputable def linForm : V →ₗ[ℝ] Lp ℝ 2 (gaussianMeasure V 1) where
  toFun g := (memLp_inner g).toLp _
  map_add' g g' := by simp only [inner_add_left]; rfl
  map_smul' c g := by simp only [real_inner_smul_left]; rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι] (o : OrthonormalBasis ι ℝ V)

private theorem e_single (j : ι) : (stdCoords o).vec (Pi.single j 1) = linForm (√(2 * π) • o j) := by
  simp only [StdCoords.vec, funext (heProd_single j)]
  rfl

private theorem linForm_eq (g : V) : linForm g = ∑ j, (⟪o j, g⟫_ℝ / √(2 * π)) • (stdCoords o).vec (Pi.single j 1) := by
  conv_lhs => rw [← o.sum_repr' g, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e_single, ← linForm.map_smul, smul_smul, div_mul_cancel₀ _ (by positivity)]

/-- The space `ℋ_1` consists of the linear forms. -/
private theorem part_one : part (stdCoords o).basis (∑ j, · j) 1 = LinearMap.range linForm := by
  refine le_antisymm (span_le.2 ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩
    obtain ⟨j, rfl⟩ := exists_eq_single hi
    exact ⟨_, by rw [StdCoords.coe_basis, e_single]⟩
  · rintro _ ⟨g, rfl⟩
    exact linForm_eq o g ▸ sum_mem fun j _ => smul_mem _ _ (subset_span ⟨Pi.single j 1, by simp, by simp⟩)

include o in
/-- `⟪⟪y', ·⟫, ⟪y, ·⟫⟫_ν = ⟪y', y⟫ / 2π` -/
private theorem inner_linForm (y' y : V) : ⟪linForm y', linForm y⟫_ℝ = ⟪y', y⟫_ℝ / (2 * π) := by
  have on : Orthonormal ℝ fun j => (stdCoords o).vec (Pi.single j 1) :=
    (stdCoords o).orthonormal.comp _ fun j k e => by simpa [Pi.single_apply] using congrFun e j
  rw [linForm_eq o y', linForm_eq o y, on.inner_sum, ← o.sum_inner_mul_inner y' y, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conj_trivial, div_mul_div_comm, mul_self_sqrt two_pi_pos.le, real_inner_comm]

/-- `⟪F, ⟪y, ·⟫⟫_ν = ⟪∇F_1(0), y⟫ / 2π`, by Lemma 7.1. -/
private theorem inner_toLp_linForm (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) (y : V) :
    ⟪(memLp_of_le hF hb).toLp F, linForm y⟫_ℝ = ⟪grad1 F, y⟫_ℝ / (2 * π) := by
  rw [inner_grad1 hF hb, mul_div_cancel_left₀ _ two_pi_pos.ne', L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_of_le hF hb).coeFn_toLp, (memLp_inner y).coeFn_toLp] with v left right
  rw [left, show linForm y v = ⟪y, v⟫_ℝ from right, real_inner_comm y v]
  simp [mul_comm]

/-- `F^(1) = ⟪∇F_1(0), ·⟫` -/
private theorem starProjection_one [(part (stdCoords o).basis (∑ j, · j) 1).HasOrthogonalProjection]
    (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) :
    (part (stdCoords o).basis (∑ j, · j) 1).starProjection ((memLp_of_le hF hb).toLp F) = linForm (grad1 F) := by
  refine eq_starProjection_of_mem_of_inner_eq_zero (part_one o ▸ ⟨_, rfl⟩) fun w hw => ?_
  obtain ⟨y, rfl⟩ := (part_one o).le hw
  rw [inner_sub_left, inner_toLp_linForm hF hb, inner_linForm o, sub_self]

private theorem norm_toLp_le (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) : ‖(memLp_of_le hF hb).toLp F‖ ≤ b := by
  have bound : ∀ᵐ v ∂gaussianMeasure V 1, ‖(memLp_of_le hF hb).toLp F v‖ ≤ b := by
    filter_upwards [(memLp_of_le hF hb).coeFn_toLp] with v hv using hv ▸ hb v
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound ((abs_nonneg _).trans (hb 0)) bound

private theorem memLp_noise (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) {x : ℝ} (hx : 0 < 1 - x ^ 2) :
    MemLp (noise x F) 2 (gaussianMeasure V 1) :=
  memLp_of_le ((contDiff_smooth hF hb hx).continuous.comp (continuous_const_smul x)).measurable
    fun _ => abs_smooth_le hb hx _

/-- `F_θ(x)` is the mean of `F(x + √θ z)` for `z ∼ ν`. -/
theorem smooth_eq_integral (hF : Measurable F) (θ : ℝ) (x : V) :
    smooth θ F x = ∫ z, F (x + √θ • z) ∂gaussianMeasure V 1 := by
  rw [smooth, ← mul_one √θ, ← gaussianMeasure_map_smul, mul_one,
    integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]

/-- PAPER. P03 Section 9: the second formula for `U_x F (v)`. -/
theorem noise_eq_integral (hF : Measurable F) (x : ℝ) (v : V) :
    noise x F v = ∫ z, F (x • v + √(1 - x ^ 2) • z) ∂gaussianMeasure V 1 :=
  smooth_eq_integral hF _ _

/-- PAPER. P03 Lemma 9.1. Items (a), (b). The projection to `H l` is `F^(l)`. -/
theorem exists_hermite (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] :
    ∃ (H : ℕ → Submodule ℝ (Lp ℝ 2 (gaussianMeasure V 1))) (_ : ∀ l, (H l).HasOrthogonalProjection),
      (∀ l, IsClosed (H l : Set (Lp ℝ 2 (gaussianMeasure V 1)))) ∧ (Pairwise fun l l' => H l ⟂ H l') ∧
      ∀ (F : V → ℝ) (b : ℝ), Measurable F → (∀ x, |F x| ≤ b) → ∃ hF : MemLp F 2 (gaussianMeasure V 1),
        HasSum (fun l => ‖(H l).starProjection (hF.toLp F)‖ ^ 2) (‖hF.toLp F‖ ^ 2) ∧ ‖hF.toLp F‖ ^ 2 ≤ b ^ 2 ∧
        ((H 1).starProjection (hF.toLp F) =ᵐ[gaussianMeasure V 1] fun v => ⟪grad1 F, v⟫_ℝ) ∧
        ∀ x : ℝ, -1 < x → x < 1 → ∃ hU : MemLp (noise x F) 2 (gaussianMeasure V 1),
          HasSum (fun l => x ^ l • (H l).starProjection (hF.toLp F)) (hU.toLp _) := by
  let o := stdOrthonormalBasis ℝ V
  have coords : StdCoords (gaussianMeasure V 1) fun j => √(2 * π) • o j := stdCoords o
  have fin (l : ℕ) : FiniteDimensional ℝ (part coords.basis (∑ j, · j) l) := by
    refine .span_of_finite _ (((Finset.piAntidiag .univ l).finite_toSet.subset fun i hi => ?_).image _)
    simpa using hi
  refine ⟨part coords.basis (∑ j, · j), inferInstance, fun l => closed_of_finiteDimensional _, isOrtho_part _ _,
    fun F b hF hb => ⟨memLp_of_le hF hb, hasSum_norm_sq_part .., ?_, ?_, fun x lo hi => ?_⟩⟩
  · exact pow_le_pow_left₀ (norm_nonneg _) (norm_toLp_le hF hb) 2
  · rw [starProjection_one o hF hb]
    exact (memLp_inner _).coeFn_toLp
  · refine ⟨memLp_noise hF hb (by nlinarith), hasSum_part _ _ fun i => ?_⟩
    rw [coords.coe_basis, coords.inner_vec_toLp, coords.inner_vec_toLp,
      ← coords.integral_noise_mul (memLp_of_le hF hb) lo.le hi.le]
    simp only [noise_eq_integral hF]

end

/-- PAPER. P03 Lemma 9.1, the text after it: for subspaces `ℋ_l` as in the lemma, `∑ a_j U_(x_j)` acts on the component
`F^(l)` in `ℋ_l` as multiplication by `∑ a_j x_j^l`. -/
theorem hasSum_combination {ι : Type} [Fintype ι] (a x : ι → ℝ) {H : ℕ → Submodule ℝ (Lp ℝ 2 (gaussianMeasure V 1))}
    [∀ l, (H l).HasOrthogonalProjection] (ortho : Pairwise fun l l' => H l ⟂ H l')
    {hF : MemLp F 2 (gaussianMeasure V 1)} {hU : ∀ j, MemLp (noise (x j) F) 2 (gaussianMeasure V 1)}
    (expand : ∀ j, HasSum (fun l => x j ^ l • (H l).starProjection (hF.toLp F)) ((hU j).toLp _)) :
    HasSum (fun l => (∑ j, a j * x j ^ l) • (H l).starProjection (hF.toLp F)) (∑ j, a j • (hU j).toLp _) ∧
      ∀ l, (H l).starProjection (∑ j, a j • (hU j).toLp _) =
        (∑ j, a j * x j ^ l) • (H l).starProjection (hF.toLp F) := by
  have series : HasSum (fun l => (∑ j, a j * x j ^ l) • (H l).starProjection (hF.toLp F))
      (∑ j, a j • (hU j).toLp _) := by
    simpa only [Finset.sum_smul, mul_smul] using hasSum_sum fun j _ => (expand j).const_smul (a j)
  refine ⟨series, fun l => ((H l).starProjection.hasSum series).unique ?_⟩
  have other (l') (ne : l' ≠ l) : (H l).starProjection ((H l').starProjection (hF.toLp F)) = 0 :=
    (Submodule.starProjection_apply_eq_zero_iff _).2 (ortho ne ((H l').starProjection_apply_mem _))
  have own : (H l).starProjection ((H l).starProjection (hF.toLp F)) = (H l).starProjection (hF.toLp F) :=
    Submodule.starProjection_eq_self_iff.2 ((H l).starProjection_apply_mem _)
  simpa only [map_smul, own] using hasSum_single (f := fun l' => (H l).starProjection
    ((∑ j, a j * x j ^ l') • (H l').starProjection (hF.toLp F))) l fun l' ne => by rw [map_smul, other l' ne, smul_zero]

/-! ## Extrapolation -/

theorem vth_pos (g : Bool) (j : Fin J) : (0 : ℝ) < vth g J j := by
  cases g
  · simp [vth]
  · exact_mod_cast (le_vartheta j).1.trans_lt' (by norm_num)

/-- The extrapolated central differences are continuous (P03, proof of Corollary 10.4). -/
theorem continuous_extra [BorelSpace V] (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) (g : Bool) :
    Continuous (extra g J F) := by
  have each (j : Fin J) : Continuous (smooth (vth g J j) F) := (contDiff_smooth hF hb (vth_pos g j)).continuous
  unfold extra
  fun_prop

theorem periodic_extra {Λ : Submodule ℤ V} (h : Periodic Λ F) (g : Bool) : Periodic Λ (extra g J F) := by
  have smoothed (t : ℝ) : Periodic Λ (smooth t F) := fun y hy x => by simp only [smooth, add_right_comm x y, h y hy]
  intro y hy x
  have multiple (n : ℕ) : (n : ℝ) • y ∈ Λ := by simpa only [Nat.cast_smul_eq_nsmul] using nsmul_mem hy n
  simp only [extra, smul_add, neg_add, smoothed _ _ (multiple _), smoothed _ _ (neg_mem (multiple _))]

/-- PAPER. P03 Section 10: the vectors `Y^g(u)` and `Y^w(u)` depend only on the coset `u + Λ`. -/
theorem periodic_extraVec {Λ : Submodule ℤ V} {f : V → ℝ} (h : Periodic Λ f) (g : Bool) (ζ : Fin m → V) :
    Periodic Λ (extraVec g J f ζ) := fun y hy x => by
  simp only [extraVec, periodic_extra (periodic_tilt h _) g y hy]

/-- Orthogonal components are multiplied by numbers of absolute value at most `1`. -/
private theorem norm_sq_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℕ → E} {c : ℕ → ℝ} {D : E}
    {N : ℝ} (hv : Pairwise fun l l' => ⟪v l, v l'⟫_ℝ = 0) (hD : HasSum (fun l => c l • v l) D)
    (hN : HasSum (fun l => ‖v l‖ ^ 2) N) (hc : ∀ l, |c l| ≤ 1) : ‖D‖ ^ 2 ≤ N := by
  have component (l : ℕ) : ⟪v l, D⟫_ℝ = c l * ‖v l‖ ^ 2 := by
    refine (hD.mapL (innerSL ℝ (v l))).unique ?_
    convert hasSum_single l fun l' h => ?_
    · simp
    · simp [hv h.symm]
  have parseval : HasSum (fun l => ⟪D, c l • v l⟫_ℝ) (‖D‖ ^ 2) :=
    real_inner_self_eq_norm_sq D ▸ hD.mapL (innerSL ℝ D)
  refine hasSum_le (fun l => ?_) parseval hN
  rw [inner_smul_right, real_inner_comm, component, ← mul_assoc, ← sq]
  exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hc l))

private theorem norm_sq_eq {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℝ} {g : Lp ℝ 2 μ} (h : g =ᵐ[μ] f) :
    ‖g‖ ^ 2 = ∫ x, f x ^ 2 ∂μ :=
  (real_inner_self_eq_norm_sq g).symm.trans (integral_congr_ae (h.mono fun x hx => by simp [hx]))

/-- The node `x_j = j r`, `r = 1 / 2J`. -/
private noncomputable def node (J : ℕ) (j : Fin J) : ℝ := ((j : ℕ) + 1) * (1 / (2 * J))

private theorem node_pos (j : Fin J) : 0 < node J j := mul_pos (by positivity) (by positivity [j.pos])

private theorem strictMono_node : StrictMono (node J) := fun i j h => by
  have hJ : 0 < J := i.pos
  have lt : (i : ℝ) < j := mod_cast h
  unfold node
  gcongr

private theorem cast_vartheta (j : Fin J) : (vth true J j : ℝ) = 1 - node J j ^ 2 := by
  simp only [vth, Bool.cond_true, vartheta, node]
  push_cast
  ring

private theorem node_lt (j : Fin J) : node J j < 1 := by
  have pos : 0 < 1 - node J j ^ 2 := cast_vartheta j ▸ vth_pos true j
  nlinarith [node_pos j]

/-- The number by which `∑ a_j / (2 x_j) (U_(x_j) - U_(-x_j))` multiplies `ℋ_l`. -/
private noncomputable def multiplier (a x : Fin J → ℝ) (l : ℕ) : ℝ := ∑ j, a j / (2 * x j) * (x j ^ l - (-x j) ^ l)

private theorem multiplier_even (a x : Fin J → ℝ) (i : ℕ) : multiplier a x (2 * i) = 0 := by simp [multiplier, pow_mul]

private theorem multiplier_odd (a : Fin J → ℝ) {x : Fin J → ℝ} (h0 : ∀ j, 0 < x j) (i : ℕ) :
    multiplier a x (2 * i + 1) = ∑ j, a j * (x j ^ 2) ^ i := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have ne : x j ≠ 0 := (h0 j).ne'
  rw [(odd_two_mul_add_one i).neg_pow, pow_succ, pow_mul]
  field

/-- (9.1) for the nodes `w_j = x_j²`, where `|β_i| ≤ 1`. -/
private theorem exists_multiplier {x : Fin J → ℝ} (mono : StrictMono x) (h0 : ∀ j, 0 < x j) (h1 : ∀ j, x j < 1) :
    ∃ β : ℕ → ℝ, (∀ i, |β i| ≤ 1) ∧ ∀ i, multiplier (weight fun j => x j ^ 2) x (2 * i + 1) =
      (if i = 0 then 1 else 0) - (∏ j, x j ^ 2) * β i := by
  have mono_sq : StrictMono fun j => x j ^ 2 := fun i j h => pow_lt_pow_left₀ (mono h) (h0 i).le two_ne_zero
  obtain ⟨β, hs, moments⟩ := exists_moments mono_sq (fun j => pow_pos (h0 j) 2) fun j => by nlinarith [h0 j, h1 j]
  refine ⟨β, fun i => ?_, fun i => (multiplier_odd _ h0 i).trans (moments i)⟩
  exact (sq_le_one_iff_abs_le_one _).1 (le_hasSum hs i fun _ _ => sq_nonneg _)

/-- PAPER. P03 Lemma 9.1, the text after it: the multiplier of the combination with nodes `± x_j` and coefficients
`± α_j / 2 x_j` is within `∏ w_j` of `1` for `l = 1` and of `0` for all other `l`. -/
theorem abs_multiplier_le {x : Fin J → ℝ} (mono : StrictMono x) (h0 : ∀ j, 0 < x j) (h1 : ∀ j, x j < 1) (l : ℕ) :
    |∑ j, weight (fun j => x j ^ 2) j / (2 * x j) * (x j ^ l - (-x j) ^ l) - if l = 1 then 1 else 0| ≤
      ∏ j, x j ^ 2 := by
  have nonneg : 0 ≤ ∏ j, x j ^ 2 := by positivity
  obtain ⟨β, beta_le, odd⟩ := exists_multiplier mono h0 h1
  change |multiplier _ x l - _| ≤ _
  obtain ⟨i, rfl | rfl⟩ := l.even_or_odd'
  · simpa [multiplier_even] using nonneg
  · simpa [odd, abs_mul, abs_of_nonneg nonneg] using mul_le_of_le_one_right nonneg (beta_le i)

/-- For orthogonal components `v l = F^(l)` and `T = 𝒯 F`: the operator vanishes in even degrees, and by (9.1)
`𝒯 F - F^(1) = -ε_J ∑ β_i F^(2i+1)`, whose norm is at most `ε_J ‖F‖`. -/
private theorem norm_sq_sub_le {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {v : ℕ → E} {T : E} {N : ℝ}
    (hv : Pairwise fun l l' => ⟪v l, v l'⟫_ℝ = 0) (hN : HasSum (fun l => ‖v l‖ ^ 2) N)
    (acts : HasSum (fun l => multiplier (alpha J ·) (node J) l • v l) T) : ‖T - v 1‖ ^ 2 ≤ epsJ J ^ 2 * N := by
  have odd_inj : Function.Injective fun i : ℕ => 2 * i + 1 := fun _ _ h => by simpa using h
  have acts_odd : HasSum (fun i => multiplier (alpha J ·) (node J) (2 * i + 1) • v (2 * i + 1)) T := by
    refine ((odd_inj.hasSum_iff fun l hl => ?_).2 acts :)
    obtain ⟨i, rfl | rfl⟩ := l.even_or_odd'
    · rw [multiplier_even, zero_smul]
    · exact absurd ⟨i, rfl⟩ hl
  obtain ⟨β, beta_le, moments⟩ := exists_multiplier (strictMono_node (J := J)) node_pos node_lt
  have weights : (fun j => (alpha J j : ℝ)) = weight fun j => node J j ^ 2 := funext cast_alpha
  have product : ∏ j, node J j ^ 2 = epsJ J := cast_epsJ.symm
  have eps_ne : (epsJ J : ℝ) ≠ 0 := product ▸ Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero 2 (node_pos j).ne'
  have error : HasSum (fun i => -(epsJ J : ℝ) • β i • v (2 * i + 1)) (T - v 1) := by
    refine (acts_odd.sub (hasSum_ite_eq 0 (v 1))).congr_fun fun i => ?_
    rw [weights, moments, product]
    split_ifs with h <;> simp [h, sub_smul, mul_smul]
  obtain ⟨D, hD⟩ : Summable fun i => β i • v (2 * i + 1) := by
    simpa only [inv_smul_smul₀ (neg_ne_zero.2 eps_ne)] using error.summable.const_smul (-(epsJ J : ℝ))⁻¹
  have summable : Summable fun i => ‖v (2 * i + 1)‖ ^ 2 := hN.summable.comp_injective odd_inj
  have partial_le : ∑' i, ‖v (2 * i + 1)‖ ^ 2 ≤ N :=
    hasSum_le_inj (g := fun l => ‖v l‖ ^ 2) _ odd_inj (fun _ _ => sq_nonneg _) (fun _ => le_rfl) summable.hasSum hN
  calc _ = epsJ J ^ 2 * ‖D‖ ^ 2 := by
        rw [error.unique (hD.const_smul _), norm_smul, mul_pow, norm_neg, norm_eq_abs, sq_abs]
    _ ≤ epsJ J ^ 2 * ∑' i, ‖v (2 * i + 1)‖ ^ 2 := by
        grw [norm_sq_le (fun _ _ h => hv (odd_inj.ne h)) hD summable.hasSum beta_le]
    _ ≤ epsJ J ^ 2 * N := by grw [partial_le]

/-- The operator `𝒯 = ∑ α_j / (2 x_j) (U_(x_j) - U_(-x_j))`. -/
private noncomputable def opT (J : ℕ) (F : V → ℝ) (v : V) : ℝ :=
  ∑ j : Fin J, alpha J j / (2 * node J j) * (noise (node J j) F v - noise (-node J j) F v)

/-- The norm of `𝒯 F - F^(1)` is at most `ε_J b`. -/
private theorem opT_sub [BorelSpace V] (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) :
    Integrable (fun v => (opT J F v - ⟪grad1 F, v⟫_ℝ) ^ 2) (gaussianMeasure V 1) ∧
      ∫ v, (opT J F v - ⟪grad1 F, v⟫_ℝ) ^ 2 ∂gaussianMeasure V 1 ≤ epsJ J ^ 2 * b ^ 2 := by
  obtain ⟨H, _, -, ortho, expand⟩ := exists_hermite V
  obtain ⟨hF2, parseval, norm_le, first, noisy⟩ := expand F b hF hb
  choose plus sum_plus using fun j : Fin J => noisy (node J j) (by linarith [node_pos j]) (node_lt j)
  choose minus sum_minus using fun j : Fin J => noisy (-node J j) (by linarith [node_lt j]) (by linarith [node_pos j])
  let comp (l : ℕ) := (H l).starProjection (hF2.toLp F)
  let A (j : Fin J) := ((alpha J j : ℝ) / (2 * node J j)) • ((plus j).toLp _ - (minus j).toLp _)
  have coe_A (j : Fin J) : A j =ᵐ[gaussianMeasure V 1] fun v =>
      alpha J j / (2 * node J j) * (noise (node J j) F v - noise (-node J j) F v) := by
    filter_upwards [Lp.coeFn_smul ((alpha J j : ℝ) / (2 * node J j)) ((plus j).toLp _ - (minus j).toLp _),
      Lp.coeFn_sub ((plus j).toLp _) ((minus j).toLp _), (plus j).coeFn_toLp, (minus j).coeFn_toLp]
      with v smul sub left right
    rw [smul, Pi.smul_apply, sub, Pi.sub_apply, left, right, smul_eq_mul]
  have coe_diff : ⇑(∑ j, A j - comp 1) =ᵐ[gaussianMeasure V 1] fun v => opT J F v - ⟪grad1 F, v⟫_ℝ := by
    filter_upwards [Lp.coeFn_sub (∑ j, A j) (comp 1), Lp.coeFn_fun_finsetSum .univ A, ae_all_iff.2 coe_A, first]
      with v sub sum each linear
    simp only [sub, Pi.sub_apply, sum, each, comp, linear, opT]
  have acts : HasSum (fun l => multiplier (alpha J ·) (node J) l • comp l) (∑ j, A j) := by
    let a : Fin J ⊕ Fin J → ℝ := Sum.elim (fun j => alpha J j / (2 * node J j)) fun j => -(alpha J j / (2 * node J j))
    have nodes := (hasSum_combination a (Sum.elim (node J) fun j => -node J j) ortho (hF := hF2)
      (hU := Sum.rec plus minus) (Sum.rec sum_plus sum_minus)).1
    simpa only [Fintype.sum_sum_type, a, Sum.elim_inl, Sum.elim_inr, neg_mul, neg_smul, ← Finset.sum_add_distrib,
      ← sub_eq_add_neg, ← mul_sub, ← smul_sub, multiplier, A, comp] using nodes
  have inner_zero : Pairwise fun l l' => ⟪comp l, comp l'⟫_ℝ = 0 :=
    fun l l' h => (ortho h).inner_eq (Submodule.coe_mem _) (Submodule.coe_mem _)
  refine ⟨((memLp_congr_ae coe_diff).1 (Lp.memLp _)).integrable_sq, ?_⟩
  calc _ = ‖∑ j, A j - comp 1‖ ^ 2 := (norm_sq_eq coe_diff).symm
    _ ≤ epsJ J ^ 2 * ‖hF2.toLp F‖ ^ 2 := norm_sq_sub_le (v := comp) inner_zero parseval acts
    _ ≤ epsJ J ^ 2 * b ^ 2 := by gcongr

/-- The error `Δ(y) = F^g(y) - ⟪∇F_1(0), y⟫`. -/
private noncomputable def gaussErr (J : ℕ) (F : V → ℝ) (y : V) : ℝ := extra true J F y - ⟪grad1 F, y⟫_ℝ

private theorem continuous_gaussErr [BorelSpace V] (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) :
    Continuous (gaussErr J F) :=
  (continuous_extra hF hb true).sub (by fun_prop)

/-- `F^g(r v) = r 𝒯F(v)` and `⟪∇F_1(0), r v⟫ = r F^(1)(v)`. -/
private theorem gaussErr_smul (hJ : 1 ≤ J) (v : V) :
    gaussErr J F ((1 / (2 * J) : ℝ) • v) = 1 / (2 * J) * (opT J F v - ⟪grad1 F, v⟫_ℝ) := by
  set r : ℝ := 1 / (2 * J) with hr
  have r_pos : 0 < r := by positivity
  rw [gaussErr, mul_sub, inner_smul_right, extra, opT, Finset.mul_sum]
  congr 2
  ext j
  simp only [noise, cast_vartheta, neg_sq, smul_smul, neg_smul, node, ← hr]
  push_cast
  field_simp

variable [BorelSpace V]

/-- PAPER. P03 Proposition 9.4, part (a). -/
theorem extrapolate_gauss (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) (hJ : 1 ≤ J) :
    Integrable (fun u => (extra true J F u - ⟪grad1 F, u⟫_ℝ) ^ 2) (gaussianMeasure V (1 / (2 * J))) ∧
      ∫ u, (extra true J F u - ⟪grad1 F, u⟫_ℝ) ^ 2 ∂gaussianMeasure V (1 / (2 * J)) ≤ (b * epsJ J / (2 * J)) ^ 2 := by
  obtain ⟨int, bound⟩ := opT_sub (J := J) hF hb
  have meas : AEStronglyMeasurable (fun u => gaussErr J F u ^ 2)
      ((gaussianMeasure V 1).map ((1 / (2 * J) : ℝ) • ·)) := ((continuous_gaussErr hF hb).pow 2).aestronglyMeasurable
  change Integrable (fun u => gaussErr J F u ^ 2) _ ∧ ∫ u, gaussErr J F u ^ 2 ∂_ ≤ _
  rw [← mul_one (1 / (2 * J) : ℝ), ← gaussianMeasure_map_smul, integrable_map_measure meas (by fun_prop),
    integral_map (by fun_prop) meas]
  simp only [Function.comp_def, gaussErr_smul hJ, mul_pow, integral_const_mul]
  refine ⟨int.const_mul _, ?_⟩
  calc _ ≤ (1 / (2 * J) : ℝ) ^ 2 * (epsJ J ^ 2 * b ^ 2) := by gcongr
    _ = _ := by ring

/-- The mean of `F_ϑ(c (u + u'))` for `u' ∼ ν_r` and `ϑ = 1 - (c r)²` is `F_1(c u)`. -/
private theorem integral_smooth (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) {r c ϑ : ℝ} (hr : r ≠ 0) (hc : c ≠ 0)
    (hϑ : 0 < ϑ) (h : ϑ = 1 - (c * r) ^ 2) (u : V) :
    Integrable (fun u' => smooth ϑ F (c • (u + u'))) (gaussianMeasure V r) ∧
      ∫ u', smooth ϑ F (c • (u + u')) ∂gaussianMeasure V r = smooth 1 F (c • u) := by
  have cont : Continuous (smooth ϑ F) := (contDiff_smooth hF hb hϑ).continuous
  refine ⟨.of_bound (by fun_prop) b (ae_of_all _ fun _ => abs_smooth_le hb hϑ _), ?_⟩
  have law : gaussianMeasure V √((c * r) ^ 2) = (gaussianMeasure V r).map (c • ·) := by
    rw [gaussianMeasure_map_smul]
    exact gaussianMeasure_congr (sq_sqrt (sq_nonneg _))
  rw [show (1 : ℝ) = (c * r) ^ 2 + ϑ by linarith, ← smooth_smooth hF hb (by positivity) hϑ, smooth, law,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [smul_add]

/-- `F^w(u) - ⟪∇F_1(0), u⟫` is the mean of `Δ(u + u')` for `u' ∼ ν_r`. -/
private theorem integral_gaussErr (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) (hJ : 1 ≤ J) (u : V) :
    ∫ u', gaussErr J F (u + u') ∂gaussianMeasure V (1 / (2 * J)) = extra false J F u - ⟪grad1 F, u⟫_ℝ := by
  have hr : (1 / (2 * J) : ℝ) ≠ 0 := by positivity
  have width (j : Fin J) : (vth true J j : ℝ) = 1 - ((((j : ℕ) + 1 : ℕ) : ℝ) * (1 / (2 * J))) ^ 2 := by
    rw [cast_vartheta, node, Nat.cast_succ]
  have plus (j : Fin J) := integral_smooth hF hb hr (by positivity) (vth_pos true j) (width j) u
  have minus (j : Fin J) := integral_smooth hF hb (c := -(((j : ℕ) + 1 : ℕ) : ℝ)) hr (neg_ne_zero.2 (by positivity))
    (vth_pos true j) (by rw [neg_mul, neg_sq, width]) u
  simp only [neg_smul] at minus
  have int_linear : Integrable (fun y => ⟪grad1 F, y⟫_ℝ) (gaussianMeasure V (1 / (2 * J))) :=
    IsGaussian.integrable_dual _ (innerSL ℝ (grad1 F))
  have centered : ∫ y, ⟪grad1 F, y⟫_ℝ ∂gaussianMeasure V (1 / (2 * J)) = 0 := integral_odd (by simp)
  have int_term (j : Fin J) := ((plus j).1.sub' (minus j).1).const_mul (alpha J j / (2 * ((j : ℕ) + 1)) : ℝ)
  simp only [gaussErr, extra, inner_add_right]
  rw [integral_sub (integrable_finsetSum _ fun j _ => int_term j) ((integrable_const _).fun_add int_linear),
    integral_add (integrable_const _) int_linear, centered, integral_finsetSum _ fun j _ => int_term j]
  simp only [integral_const_mul, fun j => integral_sub (plus j).1 (minus j).1, fun j => (plus j).2,
    fun j => (minus j).2]
  simp [vth]

/-- PAPER. P03 Proposition 9.4, part (b). -/
theorem extrapolate_worst (hF : Measurable F) (hb : ∀ x, |F x| ≤ b) (hJ : 1 ≤ J) (u : V) :
    |extra false J F u - ⟪grad1 F, u⟫_ℝ| ≤ exp (4 * π * J ^ 2 * ‖u‖ ^ 2) * b * epsJ J / (2 * J) := by
  obtain ⟨int_err, err_le⟩ := extrapolate_gauss hF hb hJ
  rw [← integral_gaussErr hF hb hJ]
  set r : ℝ := 1 / (2 * J) with hr
  have r_pos : 0 < r := by positivity
  have cont : Continuous (gaussErr J F) := continuous_gaussErr hF hb
  let w (x : V) : ℝ := exp ((2 * π * ⟪x, u⟫_ℝ - π * ‖u‖ ^ 2) / r ^ 2)
  have density : (gaussianMeasure V r).map (u + ·) = (gaussianMeasure V r).withDensity fun x => .ofReal (w x) := by
    simpa only [sqrt_sq r_pos.le] using map_add_cgauss (pow_pos r_pos 2) u
  obtain ⟨int_w, sq_w⟩ : Integrable (fun x => w x ^ 2) (gaussianMeasure V r) ∧
      ∫ x, w x ^ 2 ∂gaussianMeasure V r = exp (2 * π * ‖u‖ ^ 2 / r ^ 2) := by
    simpa only [sqrt_sq r_pos.le] using integral_sq_density (pow_pos r_pos 2) u
  have mem_w : MemLp w 2 (gaussianMeasure V r) := (memLp_two_iff_integrable_sq (by fun_prop)).2 int_w
  have mem_err : MemLp (gaussErr J F) 2 (gaussianMeasure V r) :=
    (memLp_two_iff_integrable_sq cont.aestronglyMeasurable).2 int_err
  have b_nonneg : 0 ≤ b := (abs_nonneg _).trans (hb 0)
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  calc (∫ u', gaussErr J F (u + u') ∂gaussianMeasure V r) ^ 2
      = (∫ x, w x * gaussErr J F x ∂gaussianMeasure V r) ^ 2 := by
        rw [← integral_map (by fun_prop) cont.aestronglyMeasurable, density,
          integral_withDensity_ofReal (by fun_prop) fun _ => (exp_pos _).le]
        rfl
    _ ≤ (∫ x, w x ^ 2 ∂gaussianMeasure V r) * ∫ x, gaussErr J F x ^ 2 ∂gaussianMeasure V r :=
        sq_integral_mul_le mem_w mem_err
    _ ≤ exp (2 * π * ‖u‖ ^ 2 / r ^ 2) * (b * epsJ J / (2 * J)) ^ 2 := by
        rw [sq_w]
        exact mul_le_mul_of_nonneg_left err_le (exp_pos _).le
    _ = (b * epsJ J / (2 * J) * exp (π * ‖u‖ ^ 2 / r ^ 2)) ^ 2 := by
        rw [mul_pow, ← exp_nat_mul]
        ring_nf
    _ = _ := by
        rw [show π * ‖u‖ ^ 2 / r ^ 2 = 4 * π * J ^ 2 * ‖u‖ ^ 2 by rw [hr]; field]
        ring

end QL.P03
