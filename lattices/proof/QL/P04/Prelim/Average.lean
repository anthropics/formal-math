/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

import QL.P04.Prelim.Wishart
import Mathlib.Analysis.Complex.Liouville
public import QL.Analysis.Calculus.Holomorphic
import QL.Gauss.Continuous.Polynomial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import QL.P04.Prelim.Basic
import QL.Prob.Measure.Density
import QL.Analysis.Calculus.Line
import QL.Comb.Sums
import QL.Analysis.Matrix.Functions
import QL.Num.Special.Numbers

/-! # Paper 4, Section 2.4: convolutions with a Gaussian, and tools from analysis -/

public section

namespace QL.P04

open MeasureTheory Metric Set Filter Topology Asymptotics Matrix Real

/-! ## Tools from complex analysis and calculus for Lemmas 2.9, 4.8, 4.9 and 6.1, (4.1) and Section 7.3 -/

/-- The derivatives of the restriction of a holomorphic function to the real line. -/
theorem iteratedDeriv_re {U : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hU : DifferentiableOn ℂ U s) (j : ℕ) {x : ℝ}
    (hx : (x : ℂ) ∈ s) : iteratedDeriv j (fun t : ℝ => (U t).re) x = (iteratedDeriv j U x).re := by
  induction j generalizing x with
  | zero => simp
  | succ j ih =>
    have near : ∀ᶠ t : ℝ in 𝓝 x, (t : ℂ) ∈ s := Complex.continuous_ofReal.continuousAt.eventually_mem (hs.mem_nhds hx)
    have differentiable : DifferentiableAt ℂ (iteratedDeriv j U) x := by
      rw [iteratedDeriv_eq_iterate]
      exact (((hU.analyticOnNhd hs).iterated_deriv j) _ hx).differentiableAt
    rw [iteratedDeriv_succ, iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq (near.mono fun t ht => ih ht)]
    exact differentiable.hasDerivAt.real_of_complex.deriv

/-- Cauchy's estimate for a real function that extends to a neighborhood of a disk. -/
theorem abs_iteratedDeriv_le {U : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s) (hU : DifferentiableOn ℂ U s) {x r C : ℝ}
    (hr : 0 < r) (hx : closedBall (x : ℂ) r ⊆ s) (hC : ∀ z ∈ closedBall (x : ℂ) r, ‖U z‖ ≤ C) (j : ℕ) :
    |iteratedDeriv j (fun t : ℝ => (U t).re) x| ≤ j.factorial * C / r ^ j := by
  rw [iteratedDeriv_re hs hU j (hx (mem_closedBall_self hr.le))]
  exact (Complex.abs_re_le_norm _).trans (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr
    (hU.diffContOnCl_ball hx) fun z hz => hC z (sphere_subset_closedBall hz))

/-- The second derivative is read off from the expansion of the even part. -/
theorem iteratedDeriv_two_eq {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {c : ℝ}
    (h : (fun t => (g t + g (-t)) / 2 - g 0 - c * t ^ 2) =o[𝓝 0] fun t => t ^ 2) : iteratedDeriv 2 g 0 = 2 * c := by
  have taylor := taylor_isLittleO_univ (x₀ := 0) (n := 2) hg
  have reflected := taylor.comp_tendsto
    (show Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) by simpa using continuous_neg.tendsto (0 : ℝ))
  have difference : (fun t : ℝ => (iteratedDeriv 2 g 0 / 2 - c) * t ^ 2) =o[𝓝 0] fun t => t ^ 2 := by
    refine (h.sub (((taylor.congr_right fun t => by simp).add (reflected.congr_right fun t => by simp)).const_mul_left
      (1 / 2))).congr_left fun t => ?_
    simp [taylor_within_apply, iteratedDerivWithin_univ]
    ring
  by_contra hne
  have square :=
    (isLittleO_const_mul_left_iff (c := iteratedDeriv 2 g 0 / 2 - c) (fun e => hne (by linarith))).1 difference
  refine isLittleO_irrefl' (f' := fun t : ℝ => t ^ 2) (l := 𝓝[≠] 0) (Eventually.frequently ?_)
    (square.mono nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin] with t ht
  simpa using ht

/-- Taylor's formula with the remainder of Lagrange. -/
theorem abs_sub_taylor_le {f : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ (n + 1) f) {K : ℝ}
    (hK : ∀ t, |iteratedDeriv (n + 1) f t| ≤ K) {x : ℝ} (hx : x ≠ 0) :
    |f x - ∑ k ∈ Finset.range (n + 1), x ^ k / k.factorial * iteratedDeriv k f 0| ≤
      K * |x| ^ (n + 1) / (n + 1).factorial := by
  obtain ⟨y, -, e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := n) hx.symm hf.contDiffOn
  rw [taylor_within_apply] at e
  have : ∑ k ∈ Finset.range (n + 1), x ^ k / k.factorial * iteratedDeriv k f 0 = ∑ k ∈ Finset.range (n + 1),
      ((k.factorial : ℝ)⁻¹ * (x - 0) ^ k) • iteratedDerivWithin k f (Set.uIcc 0 x) 0 := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx.symm)
      (hf.contDiffAt.of_le (by exact_mod_cast (Finset.mem_range.1 hk).le)) Set.left_mem_uIcc]
    simp [div_eq_inv_mul]
  rw [this, e, abs_div, abs_mul, abs_pow, sub_zero, Nat.abs_cast]
  gcongr
  exact hK y

/-- Taylor's formula of order 4 for the even part. -/
theorem abs_even_sub_le {g : ℝ → ℝ} (hg : ContDiff ℝ 4 g) {C : ℝ} (hC : ∀ t, |iteratedDeriv 4 g t| ≤ 24 * C) :
    |(g 1 + g (-1)) / 2 - g 0 - 1 / 2 * iteratedDeriv 2 g 0| ≤ C := by
  have right := abs_le.1 (abs_sub_taylor_le (n := 3) hg hC one_ne_zero)
  have left := abs_le.1 (abs_sub_taylor_le (n := 3) hg hC (neg_ne_zero.2 one_ne_zero))
  norm_num [Finset.sum_range_succ, Nat.factorial] at right left
  rw [abs_le]
  constructor <;> linarith [right.1, right.2, left.1, left.2]

/-! ## Section 2.4: convolutions of bounded functions with a Gaussian -/

section
variable {ι : Type} [Fintype ι]

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {a : V → ℝ} {x v : V} {j : ℕ}

theorem dirD_smul (h : ContDiff ℝ j fun ξ : ℝ => a (x + ξ • v)) (c : ℝ) :
    dirD j a x (c • v) = c ^ j * dirD j a x v := by
  simpa [dirD, smul_smul, mul_comm] using congrFun (iteratedDeriv_comp_const_mul h c) 0

theorem iteratedDeriv_line (t : ℝ) : iteratedDeriv j (fun ξ : ℝ => a (x + ξ • v)) t = dirD j a (x + t • v) v := by
  simpa [dirD, add_smul, add_assoc] using
    (congrFun (iteratedDeriv_comp_const_add j (fun ξ : ℝ => a (x + ξ • v)) t) 0).symm

/-- From unit vectors to all vectors, for a norm `N`. -/
theorem abs_dirD_le {N : V → ℝ} (h0 : ∀ v, 0 ≤ N v) (hz : ∀ v, N v = 0 → v = 0)
    (hs : ∀ (c : ℝ) v, N (c • v) = |c| * N v) {C : ℝ} (hx : |a x| ≤ C)
    (h : ∀ v, N v = 1 → ContDiff ℝ j (fun ξ : ℝ => a (x + ξ • v)) ∧ |dirD j a x v| ≤ C * j.factorial) (v : V) :
    |dirD j a x v| ≤ C * j.factorial * N v ^ j := by
  rcases (h0 v).eq_or_lt with e | hv
  · obtain rfl := hz v e.symm
    rw [← e]
    cases j <;> simp [dirD, hx, iteratedDeriv_const]
  · obtain ⟨smooth, bound⟩ := h ((N v)⁻¹ • v) (by rw [hs, abs_of_pos (inv_pos.2 hv), inv_mul_cancel₀ hv.ne'])
    have := dirD_smul smooth (N v)
    rw [smul_inv_smul₀ hv.ne'] at this
    rw [this, abs_mul, abs_of_pos (pow_pos hv j), mul_comm]
    gcongr

end

variable {P : (ι → ℝ) → ℝ}

private theorem norm_rho (y : ι → ℝ) (z : ι → ℂ) : ‖Complex.exp (-π * ∑ i, (y i - z i) ^ 2)‖ =
    exp (-π * ∑ i, (y i - (z i).re) ^ 2) * exp (π * ∑ i, (z i).im ^ 2) := by
  rw [Complex.norm_exp, ← exp_add]
  simp [sq, Finset.sum_sub_distrib, mul_sub, Finset.sum_add_distrib, mul_add, add_assoc]

private theorem integrable_rho {c : ℝ} (hc : 0 < c) (x : ι → ℝ) :
    Integrable fun y : ι → ℝ => exp (-c * ∑ i, (y i - x i) ^ 2) := by
  simp_rw [Finset.mul_sum, exp_sum]
  exact Integrable.fintype_prod (f := fun i t => exp (-c * (t - x i) ^ 2)) fun i =>
    (integrable_exp_neg_mul_sq hc).comp_sub_right (x i)

private theorem differentiable_averageC (hP : Measurable P) (h1 : ∀ y, |P y| ≤ 1) :
    Differentiable ℂ (averageC P) := fun z => by
  set R := ‖z‖ + 1
  refine (differentiableOn_integral (s := Metric.ball 0 R) Metric.isOpen_ball (fun _ _ => by fun_prop)
    (.of_forall fun _ => by fun_prop)
    ((integrable_rho (half_pos pi_pos) 0).mul_const (exp (π * ∑ _i : ι, R ^ 2) * exp (π * ∑ _i : ι, R ^ 2)))
    (.of_forall fun y w hw => ?_)).differentiableAt (Metric.isOpen_ball.mem_nhds (by simp [R]))
  have hw (i) : ‖w i‖ ≤ R := (norm_le_pi_norm w i).trans (mem_ball_zero_iff.1 hw).le
  have hre (i) : (w i).re ^ 2 ≤ R ^ 2 := sq_le_sq.2 (((w i).abs_re_le_norm.trans (hw i)).trans (le_abs_self R))
  have him (i) : (w i).im ^ 2 ≤ R ^ 2 := sq_le_sq.2 (((w i).abs_im_le_norm.trans (hw i)).trans (le_abs_self R))
  rw [norm_mul, norm_rho, Complex.norm_real, ← mul_assoc (exp _), ← exp_add (-(π / 2) * _)]
  refine (mul_le_of_le_one_left (by positivity) (h1 y)).trans ?_
  refine mul_le_mul (exp_le_exp.2 ?_)
    (exp_le_exp.2 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => him i) pi_pos.le))
    (by positivity) (by positivity)
  · simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.zero_apply, sub_zero]
    exact Finset.sum_le_sum fun i _ => by
      nlinarith [mul_nonneg pi_pos.le (sq_nonneg (y i - 2 * (w i).re)), hre i, pi_pos]

/-- The extension depends measurably on parameters. -/
theorem measurable_averageC {α : Type} [MeasurableSpace α] {P : α → (ι → ℝ) → ℝ} (hP : Measurable (Function.uncurry P))
    {z : α → ι → ℂ} (hz : Measurable z) : Measurable fun ω => averageC (P ω) (z ω) :=
  (StronglyMeasurable.integral_prod_right (f := fun ω (y : ι → ℝ) => P ω y * Complex.exp (-π * ∑ i, (y i - z ω i) ^ 2))
    (Measurable.stronglyMeasurable (by unfold Function.uncurry; fun_prop))).measurable

variable [DecidableEq ι]

private theorem integral_normal_one (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    ∫ g, f (x + g) ∂normalVec 1 = ∫ y, f y * exp (-π * ∑ i, (y i - x i) ^ 2) := by
  rw [normal_density PosDef.one, ← integral_add_left_eq_self (fun y => f y * _) x,
    integral_withDensity_ofReal (by simp only [rhoM, quad_apply]; fun_prop) fun _ => by unfold rhoM; positivity]
  simp [rhoM, quad_apply, dotProduct, sq, mul_comm]

private theorem averageC_ofReal (x : ι → ℝ) : averageC P (fun i => x i) = average P x := by
  rw [average, ← normalVec_one, integral_normal_one, ← integral_complex_ofReal, averageC]
  simp

private theorem norm_averageC_le (h1 : ∀ y, |P y| ≤ 1) (z : ι → ℂ) : ‖averageC P z‖ ≤ exp (π * ∑ i, (z i).im ^ 2) := by
  have h := integral_normal_one (fun _ => 1) fun i => (z i).re
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, one_mul] at h
  refine (norm_integral_le_of_norm_le
    ((integrable_rho pi_pos fun i => (z i).re).mul_const (exp (π * ∑ i, (z i).im ^ 2)))
    (.of_forall fun y => ?_)).trans_eq (by rw [integral_mul_const, ← h, one_mul])
  rw [norm_mul, norm_rho, Complex.norm_real]
  exact mul_le_of_le_one_left (by positivity) (h1 y)

theorem contDiff_average (hP : Measurable P) (h1 : ∀ y, |P y| ≤ 1) (j : ℕ) : ContDiff ℝ j (average P) := by
  have h := (contDiffOn_univ.1 (contDiffOn_of_differentiableOn isOpen_univ j
    (differentiable_averageC hP h1).differentiableOn)).restrict_scalars ℝ
  have e : average P = fun x => Complex.reCLM (averageC P fun i => Complex.ofRealCLM (x i)) := by
    funext x
    simp [averageC_ofReal]
  rw [e]
  fun_prop

/-- PAPER. P04 Lemma 2.9; the extension of `u = average P` is `averageC P`. -/
theorem lem_average (hP : Measurable P) (h1 : ∀ y, |P y| ≤ 1) :
    (Differentiable ℂ (averageC P) ∧ (∀ x : ι → ℝ, averageC P (fun i => x i) = average P x) ∧
      ∀ z : ι → ℂ, ‖averageC P z‖ ≤ exp (π * ∑ i, (z i).im ^ 2)) ∧
    ∀ j x v, |dirD j (average P) x v| ≤ 24 * j.factorial * norm₂ v ^ j := by
  have exp_pi_lt : exp π < 24 := exp_pi_bounds.2
  refine ⟨⟨differentiable_averageC hP h1, averageC_ofReal, norm_averageC_le h1⟩, fun j x => ?_⟩
  refine abs_dirD_le (N := norm₂) (fun _ => norm_nonneg _) (fun _ zero => by simpa using zero) norm₂_smul ?_
    fun v unit => ⟨(contDiff_average hP h1 j).comp (by fun_prop), ?_⟩
  · have real := norm_averageC_le h1 fun i => x i
    simp only [averageC_ofReal, Complex.norm_real, norm_eq_abs, Complex.ofReal_im] at real
    exact real.trans (by simp)
  let U (ξ : ℂ) := averageC P fun i => x i + ξ * v i
  have entire : Differentiable ℂ U := (differentiable_averageC hP h1).comp (by fun_prop)
  have disk (ξ) (hξ : ξ ∈ closedBall ((0 : ℝ) : ℂ) 1) : ‖U ξ‖ ≤ exp π := by
    have im_le : |ξ.im| ≤ 1 := (Complex.abs_im_le_norm ξ).trans (by simpa using hξ)
    have squares : ∑ i, v i ^ 2 = 1 := by simpa [dotProduct, sq] using norm₂_eq_one.1 unit
    refine (norm_averageC_le h1 _).trans (exp_le_exp.2 ?_)
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, mul_zero, zero_add, mul_pow,
      ← Finset.mul_sum, squares, mul_one]
    exact mul_le_of_le_one_right pi_pos.le ((sq_le_one_iff_abs_le_one _).2 im_le)
  have line : (fun ξ : ℝ => average P (x + ξ • v)) = fun ξ : ℝ => (U ξ).re := funext fun ξ => by
    rw [← Complex.ofReal_re (average _ _), ← averageC_ofReal]
    simp [U]
  calc |dirD j (average P) x v| ≤ j.factorial * exp π / 1 ^ j :=
        dirD.eq_1 j (average P) x v ▸ line ▸
          abs_iteratedDeriv_le isOpen_univ entire.differentiableOn one_pos (Set.subset_univ _) disk j
    _ ≤ 24 * j.factorial := by
      rw [one_pow, div_one, mul_comm]
      gcongr

end

/-! ## Second derivatives and Gaussian moments for Lemmas 4.8 and 4.9 -/

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

/-! ### Derivatives -/

theorem dirD_one_eq {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x v : ι → ℝ) : dirD 1 f x v = fderiv ℝ f x v := by
  simpa [dirD] using (hasDerivAt_along (x := x) (v := v) (t := 0) (hf.differentiable (by simp) x)).deriv

private theorem continuous_frobIp : Continuous fun Y : Matrix ρ ι ℝ => frobIp Y Y := by
  simp only [frobIp_trace]
  fun_prop

variable [DecidableEq ι] [DecidableEq κ]

theorem clm_eq_sum {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] (L : (ι → ℝ) →L[ℝ] W) (v : ι → ℝ) :
    L v = ∑ i, v i • L (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp

/-- The second derivative in the direction `v` is the quadratic form of a symmetric matrix; the proof takes the matrix
of the second partial derivatives. -/
theorem exists_hess_vec {f : (ι → ℝ) → ℝ} (hf : ContDiff ℝ 2 f) (x : ι → ℝ) :
    ∃ E : Matrix ι ι ℝ, E.IsSymm ∧ ∀ v, dirD 2 f x v = quad E v := by
  refine ⟨.of fun i j => fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1),
    .ext fun i j => hf.contDiffAt.isSymmSndFDerivAt (by simp) _ _, fun v => ?_⟩
  have first : deriv (fun ξ : ℝ => f (x + ξ • v)) = fun ξ => fderiv ℝ f (x + ξ • v) v :=
    funext fun t => (hasDerivAt_along (hf.differentiable (by simp) _) rfl).deriv
  have second := (hasDerivAt_along (x := x) (v := v) (t := 0)
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) x)).clm_apply (hasDerivAt_const 0 v)
  rw [dirD, iteratedDeriv_succ, iteratedDeriv_one, first, second.deriv]
  rw [map_zero, add_zero, clm_eq_sum _ v, clm_eq_sum _ v]
  simp only [quad_apply, dotProduct, mulVec, of_apply, Finset.mul_sum, _root_.sum_apply, _root_.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-! ### Matrices with independent Gaussian rows -/

private theorem exp_moment {c : ℝ} (hc : c < 1) : Integrable (fun x => exp (π * c * x ^ 2)) (Common.realGaussian 1) ∧
    ∫ x, exp (π * c * x ^ 2) ∂Common.realGaussian 1 = (√(1 - c))⁻¹ := by
  have small : π * c * 1 ^ 2 < π := by nlinarith [pi_pos]
  simpa [mul_div_cancel_left₀ _ pi_ne_zero] using integral_exp_norm_sq_gaussianMeasure (F := ℝ) one_pos small

/-- `Σ = ∑ λ_j E_j E_jᵀ` with orthonormal `E_j`; the columns of `A` are the vectors `√λ_j E_j`. -/
theorem exists_factor {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : ∃ (N : ℕ) (A : Matrix ι (Fin N) ℝ) (d : Fin N → ℝ),
    (∀ j, 0 ≤ d j) ∧ S = A * Aᵀ ∧ Aᵀ * A = diagonal d ∧ ∑ j, d j = S.trace := by
  obtain ⟨O, eigen⟩ := hS.1.exists_spectral₀
  set d := hS.1.eigenvalues₀
  have nonneg : ∀ j, 0 ≤ d j := eigen.posSemidef_iff.1 hS
  have root : diagonal (fun j => √(d j)) * diagonal (fun j => √(d j)) = diagonal d := by
    simp [mul_self_sqrt (nonneg _)]
  refine ⟨_, O * diagonal fun j => √(d j), d, nonneg, ?_, ?_, eigen.trace_eq.symm⟩ <;>
    rw [transpose_mul, diagonal_transpose, Matrix.mul_assoc]
  · rw [← Matrix.mul_assoc (diagonal _), root, ← Matrix.mul_assoc, ← eigen.eq]
  · rw [← Matrix.mul_assoc Oᵀ, eigen.left, Matrix.one_mul, root]

omit [DecidableEq ι] in
private theorem frobIp_tmat_mul {E : Matrix ι κ ℝ} {d : κ → ℝ} (gram : Eᵀ * E = diagonal d) (g : ρ × κ → ℝ) :
    frobIp (Matrix.ofPairs g * Eᵀ) (Matrix.ofPairs g * Eᵀ) = ∑ p, d p.2 * g p ^ 2 := by
  rw [frobIp_trace, trace_mul_comm, transpose_mul, transpose_transpose, ← Matrix.mul_assoc, Matrix.mul_assoc _ Eᵀ, gram]
  simp [trace, Matrix.mul_apply, Matrix.ofPairs, Fintype.sum_prod_type, diagonal_apply, sq, mul_comm, mul_left_comm]

/-- `E exp(π c ‖w‖²) ≤ (1 - c tr Σ)^(-1/2)`, multiplied over independent rows `w`; the proof computes the left side as
`det(I - c Σ)^(-1/2)` (proof of Lemma 4.8). -/
theorem rows_exp {S : Matrix ι ι ℝ} (hS : S.PosSemidef) {c : ℝ} (hc : 0 ≤ c) (h : c * S.trace < 1) :
    Integrable (fun Y => exp (π * c * frobIp Y Y)) (rows ρ S) ∧
    ∫ Y, exp (π * c * frobIp Y Y) ∂rows ρ S ≤ (√(1 - c * S.trace))⁻¹ ^ Fintype.card ρ := by
  obtain ⟨N, E, d, hd, rfl, gram, htr⟩ := exists_factor hS
  have hlt (i) : c * d i < 1 := (mul_le_mul_of_nonneg_left
    ((Finset.single_le_sum (fun i _ => hd i) (Finset.mem_univ i)).trans_eq htr) hc).trans_lt h
  have hm : AEStronglyMeasurable (fun Y : Matrix ρ ι ℝ => exp (π * c * frobIp Y Y)) (rows ρ (E * Eᵀ)) :=
    (continuous_exp.comp (continuous_const.mul continuous_frobIp)).aestronglyMeasurable
  have product (g : ρ × Fin N → ℝ) :
      exp (π * c * frobIp (Matrix.ofPairs g * Eᵀ) (Matrix.ofPairs g * Eᵀ)) = ∏ p, exp (π * (c * d p.2) * g p ^ 2) := by
    simp only [frobIp_tmat_mul gram, Finset.mul_sum, exp_sum, mul_assoc]
  have det_eq : (1 - c • (E * Eᵀ)).det = ∏ i, (1 - c * d i) := by
    rw [← Matrix.smul_mul, det_one_sub_mul_comm, Matrix.mul_smul, gram, ← diagonal_smul, ← diagonal_one, diagonal_sub,
      det_diagonal]
    rfl
  have trace_le : 1 - c * (E * Eᵀ).trace ≤ (1 - c • (E * Eᵀ)).det := by
    rw [det_eq, ← htr, Finset.mul_sum]
    exact Finset.one_sub_sum_le_prod_one_sub (fun i _ => mul_nonneg hc (hd i)) fun i _ => (hlt i).le
  have law := measurePreserving_rows (ρ := ρ) 1 E
  rw [one_pow, one_smul] at law
  rw [← law.integrable_comp hm, ← law.hasLaw.integral_comp hm]
  simp only [Function.comp_def, product]
  refine ⟨Integrable.fintype_prod (f := fun (p : ρ × Fin N) x => exp (π * (c * d p.2) * x ^ 2)) fun p =>
    (exp_moment (hlt _)).1, ?_⟩
  calc _ = (√(1 - c • (E * Eᵀ)).det)⁻¹ ^ Fintype.card ρ := by
        rw [integral_fintype_prod_eq_prod fun (p : ρ × Fin N) x => exp (π * (c * d p.2) * x ^ 2)]
        simp only [fun i => (exp_moment (hlt i)).2, Fintype.prod_prod_type, Finset.prod_const, Finset.card_univ,
          Finset.prod_inv_distrib]
        rw [← sqrt_prod _ fun i _ => (sub_pos.2 (hlt i)).le, ← inv_pow, det_eq]
    _ ≤ _ := by gcongr

/-- `E Y_rc Y_r'c' = δ_rr' Δ_cc' / (2π)` (proof of Lemma 4.9). -/
theorem rows_mul [DecidableEq ρ] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (p q : ρ × ι) :
    Integrable (fun Y => vec Y p * vec Y q) (rows ρ S) ∧
    ∫ Y, vec Y p * vec Y q ∂rows ρ S = if p.1 = q.1 then S p.2 q.2 / (2 * π) else 0 := by
  obtain ⟨N, E, -, -, factor, -⟩ := exists_factor (hS.smul (inv_pos.2 two_pi_pos).le)
  have law := measurePreserving_rows (ρ := ρ) √(2 * π) E
  rw [sq_sqrt two_pi_pos.le, ← factor, smul_inv_smul₀ two_pi_pos.ne', realGaussian_sqrt_two_pi] at law
  have hm : AEStronglyMeasurable (fun Y : Matrix ρ ι ℝ => vec Y p * vec Y q) (rows ρ S) :=
    Continuous.aestronglyMeasurable (by unfold vec; fun_prop)
  let row (p : ρ × ι) (x : ρ × Fin N) : ℝ := if x.1 = p.1 then E p.2 x.2 else 0
  have e (g : ρ × Fin N →
    ℝ) : vec (Matrix.ofPairs g * Eᵀ) p * vec (Matrix.ofPairs g * Eᵀ) q = quad (vecMulVec (row p) (row q)) g := by
    rw [quad_apply, vecMulVec_mulVec, dotProduct_smul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
    simp [row, dotProduct, vec, Matrix.ofPairs, Matrix.mul_apply, Fintype.sum_prod_type, mul_comm]
  rw [← law.integrable_comp hm, ← law.hasLaw.integral_comp hm]
  simp only [Function.comp_def, e, integral_quad_pi, trace_vecMulVec]
  refine ⟨by simpa using integrable_quad_pow_pi _ 1, ?_⟩
  rw [div_eq_inv_mul, show _ * S p.2 q.2 = _ from congrFun₂ factor p.2 q.2]
  simp [row, dotProduct, Fintype.sum_prod_type, Matrix.mul_apply, eq_comm (a := q.1)]

/-- `(2π)² E ‖Y‖_F⁴ ≤ (R² + 2R) (tr Δ)²`; the proof computes the left side as `(R tr Δ)² + 2 R tr Δ²` (proof of
Lemma 4.9). -/
theorem rows_four {S : Matrix ι ι ℝ} (hS : S.PosSemidef) :
    Integrable (fun Y => frobIp Y Y ^ 2) (rows ρ S) ∧
    (2 * π) ^ 2 * ∫ Y, frobIp Y Y ^ 2 ∂rows ρ S ≤ (Fintype.card ρ ^ 2 + 2 * Fintype.card ρ) * S.trace ^ 2 := by
  classical
  obtain ⟨N, E, d, hd, factor, gram, htr⟩ := exists_factor (hS.smul (inv_pos.2 two_pi_pos).le)
  have law := measurePreserving_rows (ρ := ρ) √(2 * π) E
  rw [sq_sqrt two_pi_pos.le, ← factor, smul_inv_smul₀ two_pi_pos.ne', realGaussian_sqrt_two_pi] at law
  have hm : AEStronglyMeasurable (fun Y : Matrix ρ ι ℝ => frobIp Y Y ^ 2) (rows ρ S) :=
    (continuous_frobIp.pow 2).aestronglyMeasurable
  have e (g : ρ × Fin N → ℝ) : frobIp (Matrix.ofPairs g * Eᵀ) (Matrix.ofPairs g * Eᵀ) = quad (diagonal fun p =>
    d p.2) g := by
    simp [frobIp_tmat_mul gram, quad_apply, dotProduct, mulVec_diagonal, sq, mul_left_comm]
  rw [← law.integrable_comp hm, ← law.hasLaw.integral_comp hm]
  simp only [Function.comp_def, e, integral_quad_diagonal_sq]
  refine ⟨integrable_quad_pow_pi _ 2, ?_⟩
  have scaled : S = (2 * π) • (E * Eᵀ) := by rw [← factor, smul_inv_smul₀ two_pi_pos.ne']
  have trace_sq : (S * S).trace = (2 * π) ^ 2 * ∑ i, d i ^ 2 := by
    rw [scaled, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, Matrix.mul_assoc, trace_mul_comm,
      Matrix.mul_assoc Eᵀ, Matrix.mul_assoc E, ← Matrix.mul_assoc Eᵀ, gram]
    simp [sq, trace]
  rw [trace_smul, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ two_pi_pos.ne'] at htr
  have squares : (S * S).trace ≤ S.trace ^ 2 := by
    grw [trace_sq, Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hd i, ← htr, ← mul_pow]
  calc _ = (Fintype.card ρ * S.trace) ^ 2 + 2 * Fintype.card ρ * (S * S).trace := by
        simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← htr, trace_sq]
        ring
    _ ≤ (Fintype.card ρ * S.trace) ^ 2 + 2 * Fintype.card ρ * S.trace ^ 2 := by gcongr
    _ = _ := by ring

theorem rows_neg {S : Matrix ι ι ℝ} (hS : S.PosSemidef) : (rows ρ S).map (fun Y => -Y) = rows ρ S := by
  simpa using rows_map (ρ := ρ) hS (-1 : Matrix ι ι ℝ)

theorem integrable_of_abs_le {α : Type} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ}
    (hf : Measurable f) (h1 : ∀ x, |f x| ≤ 1) : Integrable f μ :=
  .of_bound hf.aestronglyMeasurable 1 (.of_forall h1)

theorem abs_integral_le_one {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ}
    (h1 : ∀ x, |f x| ≤ 1) : |∫ x, f x ∂μ| ≤ 1 := by
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := 1) (.of_forall h1)

theorem measurable_integral {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure β} [SFinite μ]
    {f : α → β → ℝ} (hf : Measurable (Function.uncurry f)) : Measurable fun x => ∫ y, f x y ∂μ :=
  hf.stronglyMeasurable.integral_prod_right.measurable

theorem integral_rows_add {S₁ S₂ : Matrix ι ι ℝ} (h₁ : S₁.PosSemidef) (h₂ : S₂.PosSemidef) {f : Matrix ρ ι ℝ → ℝ}
    (hf : Measurable f) (h1 : ∀ x, |f x| ≤ 1) :
    ∫ Y, f Y ∂rows ρ (S₁ + S₂) = ∫ Y, ∫ G, f (Y + G) ∂rows ρ S₂ ∂rows ρ S₁ := by
  rw [← rows_add h₁ h₂, integral_map (by fun_prop) hf.aestronglyMeasurable,
    integral_prod _ (integrable_of_abs_le (by fun_prop) fun _ => h1 _)]

/-- `E ∂_Y² u(0) / 2 = tr(Θ Δ)` for `Θ_cc' = (4π)⁻¹ ∑_r ∂_rc ∂_rc' u(0)`; `E` is the Hessian (proof of Lemma 4.9). -/
private theorem integral_hess [DecidableEq ρ] (E : Matrix (ρ × ι) (ρ × ι) ℝ) {Δ : Matrix ι ι ℝ} (hΔ : Δ.PosSemidef) :
    Integrable (fun Y => quad E (vec Y)) (rows ρ Δ) ∧ 1 / 2 * ∫ Y, quad E (vec Y) ∂rows ρ Δ =
      ((of fun c c' => (4 * π)⁻¹ * ∑ r, E (r, c) (r, c')) * Δ).trace := by
  have expand (Y : Matrix ρ ι ℝ) : quad E (vec Y) = ∑ p : _ × _, E p.1 p.2 * (vec Y p.1 * vec Y p.2) := by
    simp only [quad_apply, dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type (α₁ := ρ × ι), mul_left_comm]
  have term (p : _ × _) := (rows_mul (ρ := ρ) hΔ p.1 p.2).1.const_mul (E p.1 p.2)
  refine ⟨by simpa only [expand] using integrable_finsetSum _ fun p _ => term p, ?_⟩
  simp only [expand, integral_finsetSum _ fun p _ => term p, integral_const_mul, (rows_mul hΔ _ _).2]
  simp only [trace, diag_apply, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul,
    mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_comm.trans (Finset.sum_congr rfl fun c' _ =>
    Finset.sum_congr rfl fun r _ => ?_)
  rw [show Δ c' c = Δ c c' from hΔ.1.apply c' c ▸ rfl]
  field

/-- The second part of the proof of Lemma 4.9: Taylor's formula for `u(Y) = E P(Y + G)` at `Y = G' Δ^(1/2)`. -/
theorem exists_theta [DecidableEq ρ] {P : Matrix ρ ι ℝ → ℝ} (hP : Measurable P) (bound : ∀ Y, |P Y| ≤ 1) :
    ∃ Θ : Matrix ι ι ℝ, Θ.IsSymm ∧ ∀ Δ : Matrix ι ι ℝ, Δ.PosSemidef →
      (2 * π) ^ 2 * |∫ Y, P Y ∂rows ρ (Δ + 1) - ∫ Y, P Y ∂rows ρ 1 - (Θ * Δ).trace| ≤
        24 * ((Fintype.card ρ ^ 2 + 2 * Fintype.card ρ) * Δ.trace ^ 2) := by
  have hP' : Measurable fun g : ρ × ι → ℝ => P (Matrix.ofPairs g) := by fun_prop
  have smooth := contDiff_average hP' fun _ => bound _
  have derivatives := (lem_average hP' fun _ => bound _).2
  set u := average fun g : ρ × ι → ℝ => P (Matrix.ofPairs g)
  have mean (Y : Matrix ρ ι ℝ) : ∫ G, P (Y + G) ∂rows ρ 1 = u (vec Y) := by
    rw [← gaussMat_eq_rows, gaussMat, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
    rfl
  have u_le (v) : |u v| ≤ 1 := abs_integral_le_one fun _ => bound _
  have u_meas : Measurable u := (smooth 0).continuous.measurable
  obtain ⟨E, symm, hess⟩ := exists_hess_vec (smooth 2) 0
  refine ⟨.of fun c c' => (4 * π)⁻¹ * ∑ r, E (r, c) (r, c'), .ext fun c c' => by simp [symm.apply (_, c)],
    fun Δ hΔ => ?_⟩
  obtain ⟨hess_int, second⟩ := integral_hess E hΔ
  obtain ⟨four_int, four⟩ := rows_four (ρ := ρ) hΔ
  have plus : Integrable (fun Y => u (vec Y)) (rows ρ Δ) := integrable_of_abs_le (by fun_prop) fun _ => u_le _
  have minus : Integrable (fun Y => u (-vec Y)) (rows ρ Δ) := integrable_of_abs_le (by fun_prop) fun _ => u_le _
  have symmetry : ∫ Y, u (-vec Y) ∂rows ρ Δ = ∫ Y, u (vec Y) ∂rows ρ Δ := by
    conv_rhs => rw [← rows_neg hΔ,
      integral_map continuous_neg.aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
    rfl
  have taylor (Y : Matrix ρ ι ℝ) :
      |(u (vec Y) + u (-vec Y)) / 2 - u 0 - 1 / 2 * quad E (vec Y)| ≤ 24 * frobIp Y Y ^ 2 := by
    have fourth (t : ℝ) : |iteratedDeriv 4 (fun t : ℝ => u (0 + t • vec Y)) t| ≤ 24 * (24 * frobIp Y Y ^ 2) := by
      rw [iteratedDeriv_line, frobIp, ← norm₂_sq]
      exact (derivatives 4 _ _).trans_eq (by simp only [Nat.factorial]; push_cast; ring)
    rw [← hess]
    simpa [dirD] using abs_even_sub_le (g := fun t => u (0 + t • vec Y)) ((smooth 4).comp (by fun_prop)) fourth
  have at_zero : ∫ Y, P Y ∂rows ρ 1 = u 0 := (by simp : _ = _).trans (mean 0)
  have remainder : ∫ Y, P Y ∂rows ρ (Δ + 1) - ∫ Y, P Y ∂rows ρ 1 - 1 / 2 * ∫ Y, quad E (vec Y) ∂rows ρ Δ =
      ∫ Y, ((u (vec Y) + u (-vec Y)) / 2 - u 0 - 1 / 2 * quad E (vec Y)) ∂rows ρ Δ := by
    have even : Integrable (fun Y => (u (vec Y) + u (-vec Y)) / 2) (rows ρ Δ) := (plus.add minus).div_const 2
    have centered : Integrable (fun Y => (u (vec Y) + u (-vec Y)) / 2 - u 0) (rows ρ Δ) := even.sub (integrable_const _)
    rw [integral_rows_add hΔ .one hP bound, at_zero, integral_sub centered (hess_int.const_mul _),
      integral_sub even (integrable_const _), integral_div, integral_add plus minus, symmetry, integral_const_mul]
    simp [mean]
  have error : |∫ Y, ((u (vec Y) + u (-vec Y)) / 2 - u 0 - 1 / 2 * quad E (vec Y)) ∂rows ρ Δ| ≤
      24 * ∫ Y, frobIp Y Y ^ 2 ∂rows ρ Δ := by
    rw [← integral_const_mul, ← norm_eq_abs]
    exact norm_integral_le_of_norm_le (four_int.const_mul 24) (.of_forall fun Y => (norm_eq_abs _).trans_le (taylor Y))
  rw [← second, remainder]
  calc _ ≤ (2 * π) ^ 2 * (24 * ∫ Y, frobIp Y Y ^ 2 ∂rows ρ Δ) := by gcongr
    _ ≤ _ := by linarith

/-- The expectation over `A ∼ 𝒲_R(e² I)` in the proof of Lemma 4.8: `tr(vᵀ A v)` is the sum of the squared norms of `R`
independent vectors with distribution `D_√(e² vᵀ v)`. -/
theorem wishart_exp (R : ℕ) (e : ℝ) (v : Matrix ι κ ℝ) {c : ℝ} (hc : 0 ≤ c) (h : c * (e ^ 2 * frobIp v v) < 1) :
    Integrable (fun A => exp (π * c * (vᵀ * A * v).trace)) (wishartLaw R (e ^ 2 • (1 : Matrix ι ι ℝ))) ∧
    ∫ A, exp (π * c * (vᵀ * A * v).trace) ∂wishartLaw R (e ^ 2 • (1 : Matrix ι ι ℝ)) ≤
      (√(1 - c * (e ^ 2 * frobIp v v)))⁻¹ ^ R := by
  have scale : (e ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef := PosSemidef.one.smul (sq_nonneg e)
  have image : (vᵀ * (e ^ 2 • (1 : Matrix ι ι ℝ)) * vᵀᵀ).PosSemidef := by
    simpa using scale.mul_mul_conjTranspose_same vᵀ
  have trace_image : (vᵀ * (e ^ 2 • (1 : Matrix ι ι ℝ)) * vᵀᵀ).trace = e ^ 2 * frobIp v v := by
    simp [frobIp_trace]
  have moment := rows_exp (ρ := Fin R) image hc (trace_image ▸ h)
  have hm : Continuous fun Y : Matrix (Fin R) κ ℝ => exp (π * c * frobIp Y Y) :=
    continuous_exp.comp (continuous_const.mul continuous_frobIp)
  have hm' : Continuous fun A : Matrix ι ι ℝ => exp (π * c * (vᵀ * A * v).trace) := by fun_prop
  rw [trace_image, ← rows_map scale, integrable_map_measure hm.aestronglyMeasurable (by fun_prop),
    integral_map (by fun_prop) hm.aestronglyMeasurable] at moment
  rw [wishart_eq scale, integrable_map_measure hm'.aestronglyMeasurable (by fun_prop),
    integral_map (by fun_prop) hm'.aestronglyMeasurable]
  simpa only [Function.comp_def, frobIp_trace, transpose_transpose, transpose_mul, Matrix.mul_assoc, Fintype.card_fin]
    using moment

end QL.P04
