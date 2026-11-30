/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Lemmas.Three.Response
public import QL.P02.Background.Basic
import QL.Lattice.Gauss.Law.Image
import QL.Lattice.Euclid.Short.Minima
import QL.Lattice.Smoothing.Moment
import QL.Lattice.Smoothing.Closure
import QL.Num.Logs.Basic
import QL.Lattice.Gauss.Tail.Basic
import QL.Gauss.Family.Haar
import QL.Lattice.Smoothing.Subspace
import QL.Analysis.Measure.Count
public import PaperDetails.Common.Laws

/-! # Paper 2, Section 5: Gaussian samples modulo a lattice

A random element `g` of `V` and an event `𝒜` enter through the measure `𝒳 ↦ Pr[𝒜 and g ∈ 𝒳]` on `V`, which is
`(P.restrict 𝒜).map g`; the statements are about such a finite measure `ν`, so that `E[φ(g) 1_𝒜] = ∫ φ dν` and
`Pr[𝒜] = ν univ`. The printed forms are in `Trial/Text`; Lemma 5.3 is in `QL/Lattice/Smoothing/Moment`. -/

public section

namespace QL.P02

open Euclid Module InnerProductSpace Real Submodule MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Pointwise

variable {V : Type} [NormedAddCommGroup V]

section
variable [MeasurableSpace V] [BorelSpace V] {N N' : Submodule ℤ V} {ν : Measure V}

omit [BorelSpace V] in
/-- PAPER. P02, after Definition 5.1, second sentence: sublattices. -/
theorem CondGauss.mono (h : CondGauss N ν) (le : N' ≤ N) : CondGauss N' ν :=
  have ⟨m, h, e⟩ := h; ⟨m, fun y hy => h y (le hy), e⟩

private theorem lintegral_shift {m : Measure V} {y : V} (h : m.map (· + y) = m) (f : V → ℝ≥0∞) :
    ∫⁻ x, f (x + y) ∂m = ∫⁻ x, f x ∂m :=
  (lintegral_map_equiv f (MeasurableEquiv.addRight y)).symm.trans (congrArg (lintegral · f) h)

private theorem measurable_r : Measurable fun x : V => ENNReal.ofReal (gaussianWeight 1 x) :=
  (continuous_gaussianWeight 1).measurable.ennreal_ofReal

/-- After Definition 5.1: an event whose conditional probability `Φ`, given the point, is invariant under `N`. -/
theorem CondGauss.withDensity (h : CondGauss N ν) {Φ : V → ℝ≥0∞} (hΦ : Measurable Φ)
    (inv : ∀ y ∈ N, ∀ x, Φ (x + y) = Φ x) :
    CondGauss N (ν.withDensity Φ) := by
  obtain ⟨m, h, rfl⟩ := h
  refine ⟨m.withDensity Φ, fun y hy => Measure.ext_of_lintegral _ fun f hf => ?_, ?_⟩
  · rw [lintegral_map hf (measurable_add_const y), lintegral_withDensity_eq_lintegral_mul _ hΦ hf,
      lintegral_withDensity_eq_lintegral_mul _ hΦ (by fun_prop), ← lintegral_shift (h y hy) (Φ * f)]
    simp only [Pi.mul_apply, inv y hy]
  · rw [← withDensity_mul _ measurable_r hΦ, ← withDensity_mul _ hΦ measurable_r, mul_comm]

/-- The same if `Φ` is invariant only on an invariant set that carries `ν`. -/
theorem CondGauss.withDensity_on (h : CondGauss N ν) {S : Set V} (hS : MeasurableSet S) (ae : ∀ᵐ x ∂ν, x ∈ S)
    (stable : ∀ y ∈ N, ∀ x, x + y ∈ S ↔ x ∈ S) {Φ : V → ℝ≥0∞} (hΦ : Measurable Φ)
    (inv : ∀ y ∈ N, ∀ x ∈ S, Φ (x + y) = Φ x) : CondGauss N (ν.withDensity Φ) := by
  rw [withDensity_congr_ae (g := S.indicator Φ) (ae.mono fun x hx => (Set.indicator_of_mem hx _).symm)]
  refine h.withDensity (hΦ.indicator hS) fun y hy x => ?_
  by_cases hx : x ∈ S <;> simp [hx, stable y hy, inv y hy]

/-- A sample from `D_G` is Gaussian along every lattice in `G`. -/
theorem IsGaussPoint.condGauss {G : AddSubgroup V} (h : IsGaussPoint G ν) (le : N.toAddSubgroup ≤ G) :
    CondGauss N ν := by
  obtain ⟨-, m, _, rfl⟩ := h
  refine ⟨_, fun y hy => ?_, rfl⟩
  conv_rhs => rw [← map_add_right_eq_self m ⟨y, le hy⟩]
  rw [Measure.map_map (measurable_add_const y) measurable_subtype_coe,
    Measure.map_map measurable_subtype_coe (measurable_add_const _)]
  rfl

variable [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A sample from `D_(Γ + c)` is Gaussian along `Γ`. -/
theorem condGauss_cosetLaw (h : IsDiscreteLattice N) (c : V) : CondGauss N (cosetLaw N 1 c).toMeasure := by
  refine ⟨(ENNReal.ofReal (rhoCoset 1 N c))⁻¹ • Measure.sum fun y : N => .dirac (y + c),
    fun z hz => Measure.ext_of_lintegral _ fun f hf => ?_, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  · rw [lintegral_map hf (measurable_add_const z)]
    simp only [lintegral_smul_measure, lintegral_sum_measure, lintegral_dirac]
    rw [← (Equiv.addRight (⟨z, hz⟩ : N)).tsum_eq fun y : N => f (y + c)]
    simp [add_right_comm]
  · rw [lintegral_cosetLaw h one_pos, lintegral_withDensity_eq_lintegral_mul _ measurable_r hf]
    simp only [lintegral_smul_measure, lintegral_sum_measure, lintegral_dirac, smul_eq_mul, ← ENNReal.tsum_mul_left,
      Pi.mul_apply, mul_left_comm, mul_assoc]

omit [MeasurableSpace V] [BorelSpace V] in
theorem countable_of_isLat (h : IsDiscreteLattice N) : Countable N :=
  TopologicalSpace.separableSpace_iff_countable.1 inferInstance

/-- Definition 5.1 is met: a sample from `D_N` is a Gaussian sample from the closed subgroup `N`. -/
theorem isGaussPoint_cosetLaw (h : IsDiscreteLattice N) : IsGaussPoint N.toAddSubgroup (cosetLaw N 1 0).toMeasure := by
  have : DiscreteTopology N.toAddSubgroup := h
  have := MeasureTheory.isAddHaarMeasure_count (A := N.toAddSubgroup)
  have hZ := rhoCoset_pos h one_pos 0
  refine ⟨inferInstance, (ENNReal.ofReal (rhoCoset 1 N 0))⁻¹ • .count, .smul _ (by simp) (by simpa using hZ),
    Measure.ext_of_lintegral _ fun f hf => ?_⟩
  rw [lintegral_cosetLaw h one_pos, lintegral_withDensity_eq_lintegral_mul _ measurable_r hf,
    lintegral_map (measurable_r.mul hf) measurable_subtype_coe, lintegral_smul_measure, lintegral_count, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  simp only [add_zero, Pi.mul_apply, mul_left_comm, mul_assoc]
  rfl

private theorem measurable_w (h : IsDiscreteLattice N) : Measurable fun x => ENNReal.ofReal (rhoCoset 1 N x) :=
  (measurable_rhoCoset h 1).ennreal_ofReal

theorem measurable_lintegral_cosetLaw (h : IsDiscreteLattice N) {φ : V → ℝ≥0∞} (hφ : Measurable φ) :
    Measurable fun x => ∫⁻ z, φ z ∂(cosetLaw N 1 x).toMeasure := by
  have := countable_of_isLat h
  simp only [lintegral_cosetLaw h one_pos]
  exact .tsum fun y => ((measurable_r.comp (measurable_const_add _)).mul (measurable_w h).inv).mul
    (hφ.comp (measurable_const_add _))

/-- P02 Lemma 5.2 for the law `ν` of `g` on the event; as printed: `CondGaussOn.lintegral_eq`. -/
theorem CondGauss.lintegral_eq (hN : IsDiscreteLattice N) (h : CondGauss N ν) {φ ψ : V → ℝ≥0∞} (hφ : Measurable φ)
    (hψ : Measurable ψ) (inv : ∀ y ∈ N, ∀ x, ψ (x + y) = ψ x) :
    ∫⁻ x, φ x * ψ x ∂ν = ∫⁻ x, (∫⁻ z, φ z ∂(cosetLaw N 1 x).toMeasure) * ψ x ∂ν := by
  obtain ⟨m, h, rfl⟩ := h
  have := countable_of_isLat hN
  have hw := measurable_w hN
  have hr := measurable_r (V := V)
  let G (y : N) (x : V) : ℝ≥0∞ :=
    .ofReal (gaussianWeight 1 (-y + x)) *
      (.ofReal (gaussianWeight 1 x) * (ENNReal.ofReal (rhoCoset 1 N x))⁻¹ * φ x * ψ x)
  have hG (y) : Measurable (G y) := (hr.comp (measurable_const_add _)).mul (((hr.mul hw.inv).mul hφ).mul hψ)
  rw [lintegral_withDensity_eq_lintegral_mul _ hr (hφ.fun_mul hψ),
    lintegral_withDensity_eq_lintegral_mul _ hr ((measurable_lintegral_cosetLaw hN hφ).fun_mul hψ)]
  symm
  calc _ = ∫⁻ x, ∑' y : N, G y (x + y) ∂m := lintegral_congr fun x => by
        simp only [Pi.mul_apply, lintegral_cosetLaw hN one_pos, G, rhoCoset_add_mem (Subtype.prop _),
          fun y : N => inv y y.2 x, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, neg_add_cancel_comm_assoc]
        simp only [add_comm x]
    _ = ∫⁻ x, ∑' y : N, G y x ∂m := by
        rw [lintegral_tsum fun y => (hG y).aemeasurable,
          lintegral_tsum fun y : N => ((hG y).fun_comp (measurable_add_const _)).aemeasurable]
        exact tsum_congr fun y => lintegral_shift (h y y.2) (G y)
    _ = _ := lintegral_congr fun x => by
        have mass : ∑' y : N, ENNReal.ofReal (gaussianWeight 1 (-y + x)) = .ofReal (rhoCoset 1 N x) :=
          ((Equiv.neg N).tsum_eq fun y : N => ENNReal.ofReal (gaussianWeight 1 (y + x))).trans
            (ofReal_rhoCoset hN one_pos x).symm
        have cancel : ENNReal.ofReal (rhoCoset 1 N x) * (ENNReal.ofReal (rhoCoset 1 N x))⁻¹ = 1 :=
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.2 (rhoCoset_pos hN one_pos x)).ne' ENNReal.ofReal_ne_top
        simp only [G, ENNReal.tsum_mul_right, mass, Pi.mul_apply]
        rw [← one_mul (_ * (φ x * ψ x)), ← cancel]
        ring

/-- Lemma 5.2 for an event: a bound on every coset. -/
theorem CondGauss.measure_le (hN : IsDiscreteLattice N) (h : CondGauss N ν) [IsFiniteMeasure ν] {A : Set V}
    (hA : MeasurableSet A) {r : ℝ} (le : ∀ x, (cosetLaw N 1 x).prob A ≤ r) : ν.real A ≤ r * ν.real Set.univ := by
  have hr := (PMF.pr_nonneg ..).trans (le 0)
  have := h.lintegral_eq hN (φ := A.indicator 1) (ψ := 1) (measurable_one.indicator hA) measurable_one fun _ _ _ => rfl
  simp only [Pi.one_apply, mul_one, lintegral_indicator_one hA] at this
  rw [Measure.real, Measure.real, this, ← ENNReal.toReal_ofReal hr, ← ENNReal.toReal_mul, ← lintegral_const]
  refine ENNReal.toReal_mono (by simp [ENNReal.mul_eq_top]) (lintegral_mono fun x => ?_)
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hA, ← PMF.ofReal_pr]
  exact ENNReal.ofReal_le_ofReal (le x)

/-- Lemma 5.2, applied to the positive and the negative part of an integrable function. -/
theorem CondGauss.integral_eq (hN : IsDiscreteLattice N) (h : CondGauss N ν) {f : V → ℝ} (hm : Measurable f)
    (hf : Integrable f ν) (hf' : ∀ x, Integrable f (cosetLaw N 1 x).toMeasure) : ∫ x, f x ∂ν = ∫ x, ∫ z,
      f z ∂(cosetLaw N 1 x).toMeasure ∂ν := by
  have part {g : V → ℝ} (hm : Measurable g) (hg : Integrable g ν) :
      Integrable (fun x => (∫⁻ z, .ofReal (g z) ∂(cosetLaw N 1 x).toMeasure).toReal) ν ∧
        (∫⁻ x, .ofReal (g x) ∂ν).toReal = ∫ x, (∫⁻ z, .ofReal (g z) ∂(cosetLaw N 1 x).toMeasure).toReal ∂ν := by
    have e := h.lintegral_eq hN hm.ennreal_ofReal (ψ := 1) measurable_one fun _ _ _ => rfl
    simp only [Pi.one_apply, mul_one] at e
    have m := (measurable_lintegral_cosetLaw hN hm.ennreal_ofReal).aemeasurable (μ := ν)
    have fin := (e ▸ hg.lintegral_lt_top :).ne
    exact ⟨integrable_toReal_of_lintegral_ne_top m fin, by rw [e, integral_toReal m (ae_lt_top' m fin)]⟩
  obtain ⟨i₁, e₁⟩ := part hm hf
  obtain ⟨i₂, e₂⟩ := part hm.neg hf.neg
  simp only [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf,
    fun x => integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hf' x)]
  exact (congrArg₂ (· - ·) e₁ e₂).trans (integral_sub i₁ i₂).symm

end

end QL.P02

namespace QL.Euclid

open P02 Module Real Submodule
open scoped Pointwise

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {Λ : Submodule ℤ V}
  {ε s σ μ : ℝ}

/-- P02 Corollary 5.4 (a) with any bound `r` for the rank; as printed: `rhoSet_scale_le_rk`. -/
theorem IsSmooth.rhoSet_scale_le (hε : 0 < ε) (hs : 0 < s) (h : IsDiscreteLattice Λ) (hΛ : IsSmooth ε s Λ)
    {r : ℕ} (hr : latticeRank Λ ≤ r) (hμ : 1 ≤ μ) (hσ : √2 * μ * s ≤ σ) :
    gaussianMass √2 ((dual (σ⁻¹ • Λ) : Set V) \ {0}) ≤ ((1 + ε) ^ r - 1) ^ (μ ^ 2) := by
  have h0 : 0 < σ := lt_of_lt_of_le (by positivity) hσ
  have narrower : √2 / σ ≤ (μ * s)⁻¹ := by logs
  have smooth : gaussianMass s⁻¹ ((dual Λ : Set V) \ {0}) ≤ (1 + ε) ^ r - 1 :=
    (hΛ.gaussianMass_dual_le hs h).trans (sub_le_sub_right (pow_le_pow_right₀ (by linarith) hr) 1)
  calc _ = gaussianMass (√2 / σ) ((dual Λ : Set V) \ {0}) := gaussianMass_dual_inv_smul h0 _
    _ ≤ gaussianMass (μ * s)⁻¹ ((dual Λ : Set V) \ {0}) :=
        gaussianMass_subset_mono_width h.isLat_dual (by positivity) narrower Set.sdiff_subset
    _ ≤ gaussianMass s⁻¹ ((dual Λ : Set V) \ {0}) ^ (μ ^ 2) := gaussianMass_diff_le_rpow h.isLat_dual hs hμ
    _ ≤ _ := rpow_le_rpow (gaussianMass_nonneg ..) smooth (by positivity)

/-- PAPER. P02 Corollary 5.4 (a). -/
theorem IsSmooth.rhoSet_scale_le_rk (hε : 0 < ε) (hs : 0 < s) (h : IsDiscreteLattice Λ) (hΛ : IsSmooth ε s Λ)
    (hμ : 1 ≤ μ) (hσ : √2 * μ * s ≤ σ) :
    gaussianMass √2 ((dual (σ⁻¹ • Λ) : Set V) \ {0}) ≤ ((1 + ε) ^ latticeRank Λ - 1) ^ (μ ^ 2) :=
  hΛ.rhoSet_scale_le hε hs h le_rfl hμ hσ

/-- PAPER. P02 Corollary 5.4 (b), first claim. -/
theorem IsSmooth.span_short (hε : 0 < ε) (hs : 0 < s) (h : IsDiscreteLattice Λ) (hΛ : IsSmooth ε s Λ)
    (h0 : 1 ≤ latticeRank Λ) (le : (1 + ε) ^ latticeRank Λ - 1 ≤ 0.009) :
    span ℝ {x | x ∈ Λ ∧ ‖x‖ < √(2 * latticeRank Λ) * s} = linearSpan Λ := by
  refine (span_mono fun x hx => hx.1).eq_of_not_lt fun lt => ?_
  set S := span ℝ {x | x ∈ Λ ∧ ‖x‖ < √(2 * latticeRank Λ) * s}
  have hσ : 0 < √2 * s := by positivity
  have h' := h.smul (√2 * s)⁻¹
  have flat := hΛ.rhoSet_scale_le_rk hε hs h le_rfl (σ := √2 * s) (by simp)
  rw [one_pow, rpow_one] at flat
  have inside : (cosetLaw ((√2 * s)⁻¹ • Λ) 1 0).prob S.toAffineSubspace ≤ 0.72 :=
    pr_cosetLaw_affineSubspace_le h' (flat.trans le) (zero_mem _) (linearSpan_smul (inv_ne_zero hσ.ne') Λ ▸ lt)
  have long : (cosetLaw ((√2 * s)⁻¹ • Λ) 1 0).prob {x | 1 * √(latticeRank Λ) * 1 ≤ ‖x‖} ≤ tailFn 1 ^ latticeRank Λ :=
    pr_cosetLaw_zero_norm_tail h' one_pos (h.rk_smul (inv_ne_zero hσ.ne')).le (by linarith [inv_sqrt_two_pi_lt])
  have power : tailFn 1 ^ latticeRank Λ < 0.18 :=
    (pow_le_of_le_one (tailFn_nonneg one_pos.le) (by linarith [tailFn_one_lt]) (by omega)).trans_lt
      (by linarith [tailFn_one_lt])
  have either := (pr_cosetLaw_mono (L := (√2 * s)⁻¹ • Λ) (s := 1) (c := 0) (A := .univ)
    (B := S.toAffineSubspace ∪ {x | 1 * √(latticeRank Λ) * 1 ≤ ‖x‖}) (by
    rintro _ ⟨y, hy, rfl⟩ -
    refine or_iff_not_imp_right.2 fun lt => ?_
    simp only [add_zero, Set.mem_ofPred_eq, not_le, one_mul, mul_one] at lt ⊢
    refine S.smul_mem _ (subset_span ⟨hy, ?_⟩)
    change ‖(√2 * s)⁻¹ • y‖ < _ at lt
    rw [norm_smul, norm_of_nonneg (by positivity), inv_mul_lt_iff₀ hσ] at lt
    rw [sqrt_mul two_pos.le]
    linarith)).trans (PMF.pr_union_le ..)
  rw [PMF.pr_univ] at either
  linarith

end QL.Euclid

namespace QL.P02

open Euclid Module InnerProductSpace Real Submodule MeasureTheory

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

section
variable {Λ : Submodule ℤ V} {e ε : ℝ}

/-- Lemma 5.5 on one coset: `g_⊥` is constant, `⟨p, g⟩ ⟨p', g + c⟩ = ⟨p, x⟩ ⟨p', x⟩ + ⟨p, x⟩ ⟨p', g_⊥ + c⟩`, and Lemma
5.3 bounds the two means (`second`, `mean`). -/
private theorem abs_ex_le (h : IsDiscreteLattice Λ) (he : gaussianMass √2 ((dual Λ : Set V) \ {0}) ≤ e)
    (he' : e ≤ 1 / 2) {p p' : V} (hp : p ∈ linearSpan Λ) (h₁ : ‖p‖ = 1) (h₂ : ‖p'‖ = 1) (c x : V) :
    |(cosetLaw Λ 1 x).expectation fun g => ⟪p, g⟫_ℝ * ⟪p', g + c⟫_ℝ - ⟪p, p'⟫_ℝ / (2 * π)| ≤
      e * (1 + |⟪p', (linearSpan Λ)ᗮ.starProjection x + c⟫_ℝ|) := by
  obtain ⟨mean, second, -⟩ := moments_cosetLaw h he he' (starProjection_apply_mem (linearSpan Λ) x) p p'
  have nonneg := (gaussianMass_nonneg ..).trans he
  rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hp, h₁, h₂] at second
  rw [ex_cosetLaw_proj h one_pos]
  generalize (linearSpan Λ).starProjection x = z at mean second
  simp only [inner_add_right p, add_assoc, inner_add_right p' _ (_ + c),
    inner_right_of_mem_orthogonal hp (starProjection_apply_mem _ x), add_zero]
  generalize ⟪p', (linearSpan Λ)ᗮ.starProjection x + c⟫_ℝ = a
  have linear := ((by fun_prop : Mild fun x => ⟪p, x⟫_ℝ).summable_cosetLaw h one_pos z).hasSum
  have quadratic := ((by fun_prop : Mild fun x => ⟪p, x⟫_ℝ * ⟪p', x⟫_ℝ).summable_cosetLaw h one_pos z).hasSum
  have total := ((quadratic.add (linear.mul_right a)).sub
    ((cosetLaw Λ 1 z).hasSum_real.mul_right (⟪p, p'⟫_ℝ / (2 * π)))).tsum_eq
  rw [PMF.expectation, tsum_congr fun g => ?_, total, add_sub_right_comm, one_mul]
  · calc _ ≤ 0.5 * e * (1 * 1) + 0.7 * e * ‖p‖ * |a| := (abs_add_le ..).trans
          (add_le_add second ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_right mean (abs_nonneg a))))
      _ ≤ e * (1 + |a|) := by rw [h₁]; nlinarith [mul_nonneg nonneg (abs_nonneg a)]
  · ring

end

/-- P02 Lemma 5.5 for the law `ν` and every `ε̄` between `ρ_√2(N^* ∖ 0)` and `1/2`; as printed: `CondGaussOn.stein`. -/
theorem CondGauss.stein [MeasurableSpace V] [BorelSpace V] {N : Submodule ℤ V} {ν : Measure V} [IsFiniteMeasure ν]
    (hN : IsDiscreteLattice N) (h : CondGauss N ν) (mom : Integrable (fun x => ‖x‖ ^ 2) ν) {e : ℝ}
    (he : gaussianMass √2 ((dual N : Set V) \ {0}) ≤ e) (he' : e ≤ 1 / 2) {p p' : V} (hp : p ∈ linearSpan N)
    (h₁ : ‖p‖ = 1) (h₂ : ‖p'‖ = 1) (c : V) : |∫ g, ⟪p, g⟫_ℝ * ⟪p', g + c⟫_ℝ - ⟪p, p'⟫_ℝ / (2 * π) ∂ν| ≤
      e * ∫ g, 1 + |⟪p', (linearSpan N)ᗮ.starProjection g + c⟫_ℝ| ∂ν := by
  have square : MemLp id 2 ν := (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 mom
  have i₁ : Integrable (fun g => ⟪p, g⟫_ℝ * ⟪p', g + c⟫_ℝ) ν :=
    (square.const_inner p).integrable_mul ((square.add (memLp_const c)).const_inner p')
  have perp := (((linearSpan N)ᗮ.starProjection.comp_memLp' square).add (memLp_const c)).const_inner (𝕜 := ℝ) p'
  have i₂ : Integrable (fun g => 1 + |⟪p', (linearSpan N)ᗮ.starProjection g + c⟫_ℝ|) ν :=
    (integrable_const 1).add (perp.integrable one_le_two).abs
  have mean (x) : Integrable (fun g => ⟪p, g⟫_ℝ * ⟪p', g + c⟫_ℝ - ⟪p, p'⟫_ℝ / (2 * π)) (cosetLaw N 1 x).toMeasure ∧
      ∫ g, ⟪p, g⟫_ℝ * ⟪p', g + c⟫_ℝ - ⟪p, p'⟫_ℝ / (2 * π) ∂(cosetLaw N 1 x).toMeasure =
        (cosetLaw N 1 x).expectation fun g => ⟪p, g⟫_ℝ * ⟪p', g + c⟫_ℝ - ⟪p, p'⟫_ℝ / (2 * π) :=
    ⟨(PMF.integrable_iff_summable _).2 (Mild.summable_cosetLaw hN one_pos (by fun_prop) x), PMF.integral_eq_ex ..⟩
  rw [h.integral_eq hN (by fun_prop) (i₁.sub' (integrable_const _)) fun x => (mean x).1, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (i₂.const_mul e) (.of_forall fun x =>
    le_of_eq_of_le ((norm_eq_abs _).trans (congrArg abs (mean x).2)) (abs_ex_le hN he he' hp h₁ h₂ c x))

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
  [BorelSpace F] {N : Submodule ℤ F} {ν : Measure F} [IsFiniteMeasure ν] {W S : Submodule ℝ V}

/-- Lemma 5.6 for a linear map `T` in place of `X ↦ X ζ`, if the image of the span `U` of `N` contains `W` (proof of
Proposition 10.10). -/
theorem CondGauss.avoid_map (hN : IsDiscreteLattice N) (h : CondGauss N ν) {U : Submodule ℝ F} (hW : linearSpan N = U)
    (he : gaussianMass √2 ((dual N : Set F) \ {0}) ≤ 0.009) (c : F) {T : F →ₗ[ℝ] V} (onto : W ≤ U.map T) (hS : ¬W ≤ S) :
    ν.real {X | T (X + c) ∈ S} ≤ 0.72 * ν.real Set.univ := by
  refine h.measure_le hN (S.closed_of_finiteDimensional.preimage
    (T.continuous_of_finiteDimensional.comp (continuous_add_const c))).measurableSet fun X => ?_
  let d := (linearSpan N)ᗮ.starProjection X + c
  let 𝒳 := (linearSpan N).toAffineSubspace ⊓ S.toAffineSubspace.comap
    (T.toAffineMap.comp (AffineEquiv.constVAdd ℝ _ d).toAffineMap)
  have mem {x} : x ∈ 𝒳 ↔ x ∈ linearSpan N ∧ T (d + x) ∈ S := Iff.rfl
  have proper : 𝒳 < (linearSpan N).toAffineSubspace := by
    refine inf_le_left.lt_of_ne fun whole => hS (onto.trans ?_)
    rintro _ ⟨x, hx, rfl⟩
    have image (x) (hx : x ∈ linearSpan N) : T (d + x) ∈ S := (mem.1 (whole.ge hx)).2
    simpa using S.sub_mem (image x (hW.ge hx)) (image 0 (zero_mem _))
  rw [pr_cosetLaw_proj hN one_pos]
  refine (pr_cosetLaw_mono fun y hy hA => mem.2 ⟨add_mem (subset_span hy) (starProjection_apply_mem ..), ?_⟩).trans
    (pr_cosetLaw_affineSubspace_le hN he (starProjection_apply_mem ..) proper)
  rw [add_comm, ← add_assoc]
  exact hA

/-- P02 Lemma 5.6 for the law `ν`; `φ` identifies `F` with the space `V ⊗ E` of the linear maps from `E` to `V`. As
printed: `CondGaussOn.avoid`. -/
theorem CondGauss.avoid_hom {ν : Measure F} [IsFiniteMeasure ν] {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (φ : F ≃ₗ[ℝ] E →ₗ[ℝ] V) (hN : IsDiscreteLattice N) (h : CondGauss N ν)
    (hW : ∀ Y, Y ∈ linearSpan N ↔ ∀ x, φ Y x ∈ W) (he : gaussianMass √2 ((dual N : Set F) \ {0}) ≤ 0.009) (c : F)
    {ζ : E} (hζ : ζ ≠ 0) (hS : ¬W ≤ S) :
    ν.real {X | φ (X + c) ζ ∈ S} ≤ 0.72 * ν.real Set.univ := by
  refine h.avoid_map hN rfl he c (T := φ.toLinearMap.flip ζ) (fun w hw => ?_) hS
  let Y := φ.symm ((innerₗ E ((‖ζ‖ ^ 2)⁻¹ • ζ)).smulRight w)
  have value (x) : φ Y x = ⟪(‖ζ‖ ^ 2)⁻¹ • ζ, x⟫_ℝ • w := by simp [Y, real_inner_smul_left]
  refine ⟨Y, (hW Y).2 fun x => value x ▸ W.smul_mem _ hw, (value ζ).trans ?_⟩
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hζ)),
    one_smul]

end

/-- Lemma 5.6 for `E = ℝ^ι`. -/
theorem CondGauss.avoid {ι : Type} [Fintype ι] [MeasurableSpace V] [BorelSpace V] {N : Submodule ℤ (Tens V ι)}
    {ν : Measure (Tens V ι)} [IsFiniteMeasure ν] {W S : Submodule ℝ V} (hN : IsDiscreteLattice N) (h : CondGauss N ν)
    (hW : linearSpan N = subTensor W ι) (he : gaussianMass √2 ((dual N : Set (Tens V ι)) \ {0}) ≤ 0.009) (c : Tens V ι)
    {ζ : Vec ι} (hζ : ζ ≠ 0) (hS : ¬W ≤ S) : ν.real {X | evalAt (X + c) ζ ∈ S} ≤ 0.72 * ν.real Set.univ := by
  simpa only [tensMap_apply] using! h.avoid_hom (tensMap (EuclideanSpace.basisFun ι ℝ)) hN
    (fun Y => by simpa only [hW, tensMap_apply] using! mem_subTensor_iff_evalAt) he c hζ hS

end QL.P02
