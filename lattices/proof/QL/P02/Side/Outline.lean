/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P02.Side.Moments
public import QL.P02.Trial.Pass
import QL.P02.Hidden
public import QL.Lattice.Gauss.Tail.Width
import QL.Num.Special.Exp
import QL.Lattice.Smoothing.Moment
import QL.Lattice.Smoothing.Closure
import QL.Lattice.Geometry.Transference
import QL.Num.Logs.Basic
import QL.Lattice.Gauss.Tail.Moments
import QL.Lattice.Smoothing.Bounds
import QL.Gauss.Family.Haar
public import QL.Gauss.Family.Sum

/-! # Paper 2, Overview and Section 1.3: claims in the description of the method -/

public section

namespace QL.P02

open Euclid InnerProductSpace Real MeasureTheory Matrix Submodule
open scoped Pointwise

/-! ## The matrix `G` and the derivative -/

/-- `tr (A G)` is the covariance of `Φ` and `2π ⟨g, A g⟩`. -/
private theorem trace_mul_momentMat {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Φ : Ω → ℝ}
    (hΦ : Measurable Φ) (h01 : ∀ w, Φ w ∈ Set.Icc 0 1) {g : Ω → Vec ι} (hg : Measurable g)
    (mom : Integrable (fun w => ‖g w‖ ^ 2) μ) (A : Matrix ι ι ℝ) :
    (A * momentMat μ Φ g).trace =
      ∫ w, Φ w * (2 * π * ⟪g w, lin A (g w)⟫_ℝ) ∂μ - (∫ w, Φ w ∂μ) * ∫ w, 2 * π * ⟪g w, lin A (g w)⟫_ℝ ∂μ := by
  have bdd (w) : ‖Φ w‖ ≤ 1 := (norm_of_nonneg (h01 w).1).trans_le (h01 w).2
  have entry (i j) : Integrable (fun w => g w i * g w j) μ := by
    refine mom.mono' (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun w => ?_)
    grw [norm_mul, PiLp.norm_apply_le, PiLp.norm_apply_le, sq]
  let R w := vecMulVec (g w).ofLp (g w).ofLp
  let L : Matrix ι ι ℝ →ₗ[ℝ] ℝ := (2 * π) • traceLinearMap ι ℝ ℝ ∘ₗ .mulLeft ℝ A
  have form (w) : L (R w) = 2 * π * ⟪g w, lin A (g w)⟫_ℝ := by
    simp [L, R, trace, PiLp.inner_apply, mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul, mul_assoc]
  obtain ⟨int, mean⟩ := map_meanMat (R := R) (integrable_ofMat entry) L
  have weighted := (map_meanMat (μ := μ) (R := fun w => Φ w • (R w - meanMat μ R)) (integrable_ofMat fun i j =>
    ((entry i j).sub (integrable_const _)).bdd_mul hΦ.aestronglyMeasurable (.of_forall bdd)) L).2
  simp only [map_smul, map_sub, mean, form, smul_eq_mul, mul_sub] at int weighted
  rw [← integral_mul_const, ← integral_sub (int.bdd_mul hΦ.aestronglyMeasurable (.of_forall bdd))
    ((Integrable.of_bound hΦ.aestronglyMeasurable 1 (.of_forall bdd)).mul_const _), ← weighted]
  simp [momentMat, L, R]

section
variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V] [Fintype ι]

/-- A Gaussian sample has second moments. -/
private theorem integrable_norm_sq {𝒢 : AddSubgroup V} (h𝒢 : IsClosed (𝒢 : Set V)) (m : Measure 𝒢) [m.IsAddHaarMeasure]
    {M : V →L[ℝ] Vec ι} (bij : Function.Bijective M) :
    Integrable (fun y : 𝒢 => ‖M y‖ ^ 2) (m.tilted fun y => -π * ‖M y‖ ^ 2) := by
  have finite := gaussFinite_haar (φ := 𝒢.subtype) h𝒢.isClosedEmbedding_subtypeVal m
  have family : GaussFamily 0 (fun (_ : ℝ) y => ‖M y‖ ^ 2) 0 := by
    simpa only [add_zero] using GaussFamily.normSq (c := fun _ => 0) contDiffAt_const contDiffAt_const bij.1
  exact (integrable_tilted_iff (by simpa using family.integrable finite .one) _).2
    (family.integrable finite (.of_mild (g := fun y => ‖M y‖ ^ 2) (by fun_prop) (by fun_prop)))

variable [DecidableEq ι] {M M' : ℝ → V →L[ℝ] Vec ι} {U : Set ℝ} (hU : IsOpen U) (hM : ∀ t ∈ U, HasDerivAt M (M' t) t)
  (hM' : ContinuousOn M' U) (bij : ∀ t ∈ U, Function.Bijective (M t)) {t : ℝ} (ht : t ∈ U)
include hU hM hM' bij ht

/-- Lemma 5.7 for `c = 0`: the derivative of `E Φ(g)`, `g = M_t y`, is `-tr (A G)` for the matrix `A` of `Ṁ_t M_t⁻¹`. -/
private theorem hasDerivAt_trace {A : Matrix ι ι ℝ} (hA : ∀ y, lin A (M t y) = M' t y) {𝒢 : AddSubgroup V}
    (h𝒢 : IsClosed (𝒢 : Set V)) (m : Measure 𝒢) [m.IsAddHaarMeasure] {Φ : 𝒢 → ℝ} (hΦ : Measurable Φ)
    (h01 : ∀ y, Φ y ∈ Set.Icc 0 1) : HasDerivAt (fun t => ∫ y, Φ y ∂m.tilted fun y => -π * ‖M t y‖ ^ 2)
      (-(A * momentMat (m.tilted fun y => -π * ‖M t y‖ ^ 2) Φ fun y => M t y).trace) t := by
  obtain ⟨prob, -, deriv⟩ :=
    (hasDerivAt_tilted_haar (φ := 𝒢.subtype) h𝒢.isClosedEmbedding_subtypeVal m hΦ h01 0 hU hM hM' bij).1 t ht
  simp only [sub_zero, AddSubgroup.coe_subtype] at prob deriv
  rw [trace_mul_momentMat hΦ h01 (by fun_prop) (integrable_norm_sq h𝒢 m (bij t ht)), neg_sub]
  simpa only [hA] using deriv

omit hU hM hM' bij ht in
/-- PAPER. P02 Overview, «Informal description of the method», "Derivative": if `g = M_t y` for `y` in a fixed closed
subgroup, `d/dt E Φ(g)` is a linear function of `G`. -/
theorem exists_linear_hasDerivAt (hU : IsOpen U) (hM : ∀ t ∈ U, HasDerivAt M (M' t) t) (hM' : ContinuousOn M' U)
    (bij : ∀ t ∈ U, Function.Bijective (M t)) {t : ℝ} (ht : t ∈ U) :
    ∃ ℓ : Matrix ι ι ℝ →ₗ[ℝ] ℝ, ∀ 𝒢 : AddSubgroup V, IsClosed (𝒢 : Set V) →
    ∀ (m : Measure 𝒢) [m.IsAddHaarMeasure] (Φ : 𝒢 → ℝ), Measurable Φ → (∀ y, Φ y ∈ Set.Icc 0 1) →
      HasDerivAt (fun t => ∫ y, Φ y ∂m.tilted fun y => -π * ‖M t y‖ ^ 2)
        (ℓ (momentMat (m.tilted fun y => -π * ‖M t y‖ ^ 2) Φ fun y => M t y)) t := by
  let e := LinearEquiv.ofBijective (M t : V →ₗ[ℝ] Vec ι) (bij t ht)
  let A := toEuclideanLin.symm ((M' t : V →ₗ[ℝ] Vec ι) ∘ₗ e.symm.toLinearMap)
  have hA (y) : lin A (M t y) = M' t y := by
    rw [lin, LinearEquiv.apply_symm_apply]
    exact congrArg (M' t) (e.symm_apply_apply y)
  exact ⟨-(traceLinearMap ι ℝ ℝ ∘ₗ LinearMap.mulLeft ℝ A), fun 𝒢 h𝒢 m _ Φ hΦ h01 =>
    hasDerivAt_trace hU hM hM' bij ht hA h𝒢 m hΦ h01⟩

end

section
variable {ι : Type} [Fintype ι] {𝒢 : AddSubgroup (Vec ι)}

/-- PAPER. P02 Overview, «Informal description of the method», "Derivative": `tr G = σ d/dσ E Φ(g)` for `g = y / σ`. -/
theorem hasDerivAt_width (h𝒢 : IsClosed (𝒢 : Set (Vec ι))) (m : Measure 𝒢) [m.IsAddHaarMeasure] {Φ : 𝒢 → ℝ}
    (hΦ : Measurable Φ) (h01 : ∀ y, Φ y ∈ Set.Icc 0 1) {σ : ℝ} (hσ : 0 < σ) :
    HasDerivAt (fun σ : ℝ => ∫ y, Φ y ∂m.tilted fun y => -π * ‖σ⁻¹ • (y : Vec ι)‖ ^ 2)
      ((momentMat (m.tilted fun y => -π * ‖σ⁻¹ • (y : Vec ι)‖ ^ 2) Φ fun y => σ⁻¹ • (y : Vec ι)).trace / σ) σ := by
  classical
  have deriv := hasDerivAt_trace (M := fun σ => σ⁻¹ • .id ℝ (Vec ι)) (M' := fun σ => (-(σ ^ 2)⁻¹) • .id ℝ (Vec ι))
    isOpen_Ioi (fun t ht => by
      simpa only using! (hasDerivAt_inv (ne_of_gt ht)).smul_const (ContinuousLinearMap.id ℝ (Vec ι)))
    (by fun_prop (disch := intro x (hx : 0 < x); positivity))
    (fun t ht => (LinearEquiv.smulOfNeZero ℝ _ _ (inv_ne_zero (ne_of_gt ht))).bijective) hσ (A := -σ⁻¹ • 1)
    (fun y => by simp [lin, smul_smul, sq]) h𝒢 m hΦ h01
  simpa [div_eq_inv_mul] using deriv

/-- PAPER. P02 Overview, «Informal description of the method»: at some intermediate width, `tr G` is at least the
difference of the probabilities at two widths, divided by the logarithm of the ratio of the widths. -/
theorem exists_le_trace (h𝒢 : IsClosed (𝒢 : Set (Vec ι))) (m : Measure 𝒢) [m.IsAddHaarMeasure] {Φ : 𝒢 → ℝ}
    (hΦ : Measurable Φ) (h01 : ∀ y, Φ y ∈ Set.Icc 0 1) {σ₀ σ₁ : ℝ} (h₀ : 0 < σ₀) (lt : σ₀ < σ₁) :
    ∃ σ ∈ Set.Ioo σ₀ σ₁,
    ((∫ y, Φ y ∂m.tilted fun y => -π * ‖σ₁⁻¹ • (y : Vec ι)‖ ^ 2) -
      ∫ y, Φ y ∂m.tilted fun y => -π * ‖σ₀⁻¹ • (y : Vec ι)‖ ^ 2) /
        log (σ₁ / σ₀) ≤
          (momentMat (m.tilted fun y => -π * ‖σ⁻¹ • (y : Vec ι)‖ ^ 2) Φ fun y => σ⁻¹ • (y : Vec ι)).trace := by
  have deriv σ (hσ : σ ∈ Set.Icc σ₀ σ₁) := hasDerivAt_width h𝒢 m hΦ h01 (h₀.trans_le hσ.1)
  have deriv_log σ (hσ : σ ∈ Set.Icc σ₀ σ₁) : HasDerivAt log σ⁻¹ σ := hasDerivAt_log (h₀.trans_le hσ.1).ne'
  obtain ⟨σ, hσ, slope⟩ := exists_ratio_hasDerivAt_eq_ratio_slope _ _ lt
    (fun σ hσ => (deriv σ hσ).continuousAt.continuousWithinAt) (fun σ hσ => deriv σ (Set.Ioo_subset_Icc_self hσ)) log _
    (fun σ hσ => (deriv_log σ hσ).continuousAt.continuousWithinAt) fun σ hσ => deriv_log σ (Set.Ioo_subset_Icc_self hσ)
  have pos : 0 < σ := h₀.trans hσ.1
  refine ⟨σ, hσ, ?_⟩
  rw [div_le_iff₀' (log_pos ((one_lt_div h₀).2 lt)), log_div (h₀.trans lt).ne' h₀.ne']
  rw [← mul_div_assoc, ← div_eq_mul_inv, div_left_inj' pos.ne'] at slope
  exact slope.ge

end

/-! ## Section 1.3 -/

theorem third_le_etaZ {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) : 1 / 3 ≤ integerSmoothing ε := by
  by_contra! lt
  have mass := (two_mul_exp_le_intMass (by norm_num : (0 : ℝ) < 1 / 3)).trans ((etaZ_le_iff hε (by norm_num)).1 lt.le)
  linarith [add_one_le_exp (-π * (1 / 3) ^ 2), pi_lt_d2]

section
variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {Λ : Submodule ℤ F}
  (h : IsDiscreteLattice Λ)
include h

/-- The second moment on the coset of `c`. -/
private theorem ex_norm_sq_le (c : F) :
    π / 2 * (cosetLaw Λ 1 c).expectation (‖·‖ ^ 2) ≤ latticeRank Λ + π * ‖c‖ ^ 2 + 1 := by
  have sqrt_pow : √2 ^ latticeRank Λ ≤ exp (latticeRank Λ) := by logs
  have masses : gaussianMass 1 (Λ : Set F) / rhoCoset 1 Λ c ≤ exp (π * ‖c‖ ^ 2) := by
    rw [div_le_iff₀ (rhoCoset_pos h one_pos c), ← inv_mul_le_iff₀ (exp_pos _), ← exp_neg]
    simpa [gaussianWeight] using gaussianWeight_mul_gaussianMass_le h one_pos c
  have moment := (mul_ex_norm_sq_le_log h one_pos c).2
  grw [sqrt_pow, masses, ← exp_add, log_exp, one_pow, mul_one] at moment
  linarith

/-- The covering radius of an `s`-smooth lattice of rank `r` is at most `1.5 r^(3/2) s`, by transference. -/
private theorem distTo_le_of_smooth {ε s : ℝ} (smooth : IsSmooth ε s Λ) (hε : 0 < ε) (hε' : ε < 1) (hs : 0 < s) {c : F}
    (hc : c ∈ linearSpan Λ) : Metric.infDist c Λ ≤ √(latticeRank Λ) * (3 * s * latticeRank Λ) / 2 := by
  refine (distanceTo_le_sqrt_mul_lam h hc).trans ?_
  gcongr
  obtain rfl | ne := eq_or_ne Λ ⊥
  · simp [h.rk_eq_zero_iff.2 rfl]
  obtain ⟨w, hw, w0, shortest⟩ := exists_shortest h.isLat_dual
    (h.isLat_dual.one_le_rk_iff.1 (h.rk_dual ▸ h.one_le_rk_iff.2 ne))
  have long : 1 / 3 / s ≤ successiveMinimum (dual Λ) 1 := by
    refine shortest ▸ le_of_not_gt fun lt => w0 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
    have orth : linearSpan Λ ≤ (ℝ ∙ w)ᗮ := span_le.2 fun y hy => mem_orthogonal_singleton_iff_inner_right.2
      (inner_eq_zero_of_mem_smoothTerm hε hε' h hs hw (lt.trans_le (by gcongr; exact third_le_etaZ hε hε')) y
        ((isGreatest_smoothTerm hε h hs).2 ⟨le_rfl, smooth⟩ hy))
    exact mem_orthogonal_singleton_iff_inner_right.1 (orth hw.1)
  have product := (mul_le_mul_of_nonneg_left long (lam_nonneg Λ (latticeRank Λ))).trans (lam_mul_lam_one_dual_le h)
  logs

/-- The second moment on the cosets of a `1`-smooth lattice of rank at most `r ≥ 1`. -/
private theorem ex_norm_sq_le_of_smooth {ε : ℝ} (smooth : IsSmooth ε 1 Λ) (hε : 0 < ε) (hε' : ε < 1) {c : F}
    (hc : c ∈ linearSpan Λ) {r : ℝ} (hr : latticeRank Λ ≤ r) (one_le : 1 ≤ r) :
    (cosetLaw Λ 1 c).expectation (‖·‖ ^ 2) ≤ 6 * r ^ 3 := by
  obtain ⟨v, hv, near⟩ := (distanceTo_le_iff h).1 (distTo_le_of_smooth h smooth hε hε' one_pos hc)
  have short : ‖c - v‖ ^ 2 ≤ 9 / 4 * r ^ 3 :=
    calc _ ≤ (√r * (3 * 1 * r) / 2) ^ 2 := by grw [norm_sub_rev, near]; gcongr
      _ = _ := by rw [div_pow, mul_pow, sq_sqrt (by positivity)]; ring
  have moment := ex_norm_sq_le h (c - v)
  rw [← cosetLaw_congr h one_pos (c := c) (by simpa using hv)] at moment
  logs

end

variable {n m : ℕ}

/-- PAPER. P02 Section 1.3: for `N = M_(σ/√2)` and a matrix `X` with a discrete Gaussian distribution on a coset of
`𝒩 = σ⁻¹ N ⊗ ℤ^m`, the second moments of the component of `X` in the span of `𝒩` are those of the continuous Gaussian of
width `1`, up to an error of `poly(n m) ε`, here `28 (n m)⁴ ε`. The proof uses Lemma 5.3 if `n m ε ≤ 1/4`. -/
theorem abs_moment_sub_le {M : Submodule ℤ (Vec (Fin n))} (hM : IsDiscreteLattice M) {ε σ : ℝ} (hε : 0 < ε)
    (hε' : ε < 1) (hσ : 0 < σ) (X₀ : Tens (Vec (Fin n)) (Fin m)) :
    let 𝒩 := σ⁻¹ • latTensor (smoothTerm ε M (σ / √2)) (integerLattice (Fin m))
    ∀ p ∈ linearSpan 𝒩, ∀ p' ∈ linearSpan 𝒩,
      |(cosetLaw 𝒩 1 X₀).expectation (fun X => ⟪p, (linearSpan 𝒩).starProjection X⟫_ℝ *
      ⟪p', (linearSpan 𝒩).starProjection X⟫_ℝ) - ⟪p, p'⟫_ℝ / (2 * π)| ≤ 28 * (n * m) ^ 4 * ε * (‖p‖ * ‖p'‖) := by
  intro 𝒩 p hp p' hp'
  have hs : 0 < σ / √2 := by positivity
  have hN := isLat_smoothTerm hM ε (σ / √2)
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  have basis : IsBasis e (integerLattice (Fin m)) := ⟨e.orthonormal.linearIndependent, integerLattice_eq_span.symm⟩
  have unit : maxGramSchmidtNorm e ≤ 1 := maxGramSchmidtNorm_le_of_norm_le zero_le_one fun i => (e.orthonormal.1 i).le
  obtain ⟨lattice, -⟩ := isLat_latTensor hN (isLat_integerLattice (ι := Fin m))
  have rank_le := rk_tens_le lattice
  have smooth := (isSmooth_smoothTerm hε hM hs).tensor hε hs one_pos hN basis unit
  have h𝒩 : IsDiscreteLattice 𝒩 := lattice.smul _
  have component {v} (hv : v ∈ linearSpan 𝒩) (Z) :
      ⟪v, (linearSpan 𝒩).starProjection (Z + (linearSpan 𝒩)ᗮ.starProjection X₀)⟫_ℝ = ⟪v, Z⟫_ℝ := by
    rw [← inner_starProjection_left_eq_right, starProjection_eq_self_iff.2 hv, inner_add_right,
      inner_right_of_mem_orthogonal hv (starProjection_apply_mem ..), add_zero]
  rw [ex_cosetLaw_proj h𝒩 one_pos]
  simp only [component hp, component hp']
  have mem := starProjection_apply_mem (linearSpan 𝒩) X₀
  obtain small | large := le_or_gt (n * m * ε) (1 / 4)
  · have mass := smooth.rhoSet_scale_le hε (by positivity) lattice rank_le le_rfl (σ := σ) (le_of_eq (by field_simp))
    have power : (1 + ε) ^ (n * m) - 1 ≤ 2 * (n * m * ε) := by
      simpa using one_add_pow_sub_one_le (n := n * m) hε.le (by push_cast; linarith)
    rw [one_pow, rpow_one] at mass
    have moment := (moments_cosetLaw h𝒩 (mass.trans power) (by linarith) mem p p').2.1
    rw [starProjection_eq_self_iff.2 hp'] at moment
    exact moment.trans (mul_le_mul_of_nonneg_right (by logs) (by positivity))
  have one_le : (1 : ℝ) ≤ n * m := by logs
  have scaled : IsSmooth ε 1 𝒩 := by
    have image := smooth.of_img hε (by positivity) (inv_pos.2 hσ) lattice (A := .lsmul ℝ _ σ⁻¹)
      (fun x _ => by simp [norm_smul, abs_of_pos hσ]) h𝒩 (map_le_iff_le_comap.2 fun x hx => ⟨x, hx, rfl⟩)
      fun _ ⟨x, hx, e⟩ => subset_span ⟨x, hx, e⟩
    exact image.mono hε (by positivity) h𝒩 (by logs)
  have second := ex_norm_sq_le_of_smooth h𝒩 scaled hε hε' mem (r := n * m)
    (mod_cast (lattice.rk_smul (inv_ne_zero hσ.ne')).trans_le rank_le) one_le
  have product : |(cosetLaw 𝒩 1 ((linearSpan 𝒩).starProjection X₀)).expectation fun X => ⟪p, X⟫_ℝ * ⟪p', X⟫_ℝ| ≤
      ‖p‖ * ‖p'‖ * (6 * (n * m) ^ 3) := by
    refine (PMF.abs_ex_le_ex (g := fun X => ‖p‖ * ‖p'‖ * ‖X‖ ^ 2) (fun X _ => ?_)
      (Mild.summable_cosetLaw h𝒩 one_pos (by fun_prop) _)).trans ?_
    · grw [abs_mul, abs_real_inner_le_norm, abs_real_inner_le_norm]
      exact le_of_eq (by ring)
    · grw [PMF.ex_const_mul, second]
  have center : |⟪p, p'⟫_ℝ / (2 * π)| ≤ ‖p‖ * ‖p'‖ * (n * m) ^ 3 := by
    grw [abs_div, abs_real_inner_le_norm, abs_of_pos two_pi_pos, ← one_le_pow₀ one_le, mul_one]
    exact div_le_self (by positivity) (by linarith [pi_gt_three])
  calc _ ≤ 28 * (n * m) ^ 3 * (1 / 4) * (‖p‖ * ‖p'‖) := (abs_sub ..).trans (by linarith)
    _ ≤ 28 * (n * m) ^ 3 * (n * m * ε) * (‖p‖ * ‖p'‖) := by gcongr
    _ = _ := by ring

/-- PAPER. P02 Section 1.3, "Widths and dilations": for `P ∈ [√2, 2]`, `η̂ ∈ [1, 2] · η_ε(ℤ)` and a pair `(B, 2 d)`,
Algorithm 6.4 returns a list only at a width between `2 √2 s` and `8 s`, where `s = η_ε(ℤ) d`. -/
theorem last_width {n J : ℕ} {ε : ℝ} {b P κ η d : ℚ} (hε : 0 < ε) (hd : 0 < d) (le_P : √2 ≤ P) (P_le : P ≤ 2)
    (le_η : integerSmoothing ε ≤ η) (η_le : η ≤ 2 * integerSmoothing ε) {x : List (QVec n) × ℕ} {S : List (QVec n)}
    (returns : End.StepTwo J b κ (P * η * (2 * d)) ⊤ x (.inr (some (.inl S)))) :
    ((2 ^ x.2 * (P * η * (2 * d)) : ℚ) : ℝ) ∈
      Set.Icc (2 * √2 * (integerSmoothing ε * d)) (8 * (integerSmoothing ε * d)) := by
  obtain ⟨_, -, -, - | - | ⟨-, -, last⟩⟩ := returns
  rw [last]
  exact ⟨by logs, by logs⟩

end QL.P02
