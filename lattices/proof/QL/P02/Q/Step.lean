/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QL.P02.Q.StepBase
import QL.P02.Q.Theta
import QL.P02.Background.Basic
public import QL.Lattice.Smoothing.Smooth
public import QL.Quantum.Built.Prepare.Regev.Basic
import QL.Num.Logs.Basic
import QL.Lattice.Gauss.Tail.Basic
public import QL.Gauss.Weight.TailFn
public import QL.Ket.State.Root
import QL.Comb.Sums
import QL.Lattice.Euclid.Flag.DualBasis
import QL.Lattice.Smoothing.Subspace
import QL.Prob.Distance.Rules
public import Crypto.Util.Omega

/-! # Paper 2, Theorem 19.6 (b) and the first claim of Corollary 19.7 -/

public section

/-! ## Paper 2, proof of Theorem 19.6 (b): numbers -/

namespace QL.P02.Step

open Real

theorem tailFn_two_le : tailFn 2 ≤ exp (-10) := by unfold tailFn; interval

theorem tailFn_sqrt_three_le : tailFn √3 ≤ exp (-7) := by unfold tailFn; interval

theorem inv_sqrt_two_pi_lt_one : (√(2 * π))⁻¹ < 1 := by interval

/-- `𝔅(t)^n ≤ e^(-cn)`, and `x/(1 - x) ≤ 1.01 x ≤ 1.01 e^(-cn)` for `x = 𝔅(t)^n`. -/
theorem tail_div_le {t c : ℝ} {n : ℕ} (ht : 0 ≤ t) (h : tailFn t ≤ exp (-c)) (hc : 1 ≤ c) (hn : 8 ≤ n) :
    tailFn t ^ n ≤ exp (-c * n) ∧ tailFn t ^ n / (1 - tailFn t ^ n) ≤ 1.01 * exp (-c * n) := by
  have pow_le : tailFn t ^ n ≤ exp (-c * n) := by logs [tailFn_nonneg ht]
  have small : exp (-c * n) ≤ 1 / 1000 := by logs
  refine ⟨pow_le, ?_⟩
  calc tailFn t ^ n / (1 - tailFn t ^ n) ≤ 1.01 * tailFn t ^ n := by logs [tailFn_nonneg ht, 0.999 ≤ 1 - tailFn t ^ n]
    _ ≤ 1.01 * exp (-c * n) := by gcongr

/-- `(1 - ε) / (1 + ε) ≥ 1 - e^(-6n)` for `ε = 1.01 e^(-7n)`. -/
private theorem ratio_ge {n : ℕ} (hn : 8 ≤ n) :
    1 - exp (-6 * n : ℝ) ≤ (1 - 1.01 * exp (-7 * n)) / (1 + 1.01 * exp (-7 * n)) := by
  have small : exp (-n : ℝ) ≤ 1 / 1000 := by logs
  have split : exp (-7 * n : ℝ) = exp (-n) * exp (-6 * n) := by logs
  rw [split]
  generalize exp_pos (-n : ℝ) = x_pos, exp_pos (-6 * n : ℝ) = y_pos
  generalize exp (-n : ℝ) = x, exp (-6 * n : ℝ) = y at *
  logs

/-- `S³ (1 - 2e) ≥ 1 - 3f - 2e` for `f = 1 - S`. -/
private theorem cube_mul_ge {S e : ℝ} (h0 : 0 ≤ S) (h1 : S ≤ 1) (he : 0 ≤ e) :
    1 - (3 * (1 - S) + 2 * e) ≤ S ^ 3 * (1 - 2 * e) := by
  have cube_ge : 1 - 3 * (1 - S) ≤ S ^ 3 := by nlinarith [mul_nonneg (sq_nonneg (1 - S)) h0, sq_nonneg (1 - S)]
  have cube_le : S ^ 3 * e ≤ 1 * e := by gcongr; exact pow_le_one₀ h0 h1
  linarith

private theorem two_sub_le {x : ℝ} (h : 0 < x) : 2 - x ≤ 1 / x := by
  rw [le_div_iff₀ h]; nlinarith [sq_nonneg (x - 1)]

/-- PAPER. P02 Appendix B.1: `2e^(-2n) + e^(-n) + 4 · 2^(-2n) ≤ 2^(-n)` for `n ≥ 8`. -/
theorem errors_le {n : ℕ} (hn : 8 ≤ n) : 2 * exp (-2 * n) + (exp (-n) + 4 * 2⁻¹ ^ (2 * n)) ≤ 2⁻¹ ^ n := by logs

end QL.P02.Step

/-! ## The proof of Theorem 19.6 (b), and the first claim of Corollary 19.7 -/

namespace QL.P02

open Euclid InnerProductSpace Real Matrix Crypto.Quantum Ket
open scoped Pointwise

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {k l : ℕ} [FiniteDimensional ℝ F] {b : Fin k → F}
  {X : Submodule ℤ F} {s r : ℝ} {n : ℕ}

theorem centered_eq_bmod (c : ZMod (2 ^ l)) : centered c = Int.bmod c.val (2 ^ l) := by
  rw [centered, Int.bmod, Int.emod_eq_of_lt c.val.cast_nonneg (mod_cast c.val_lt)]
  generalize c.val = a
  exact if_congr (by generalize 2 ^ l = m; omega) rfl (by simp)

theorem centered_intCast {z : ℤ} (h : 2 * |z| < 2 ^ l) : centered (z : ZMod (2 ^ l)) = z := by
  rw [centered_eq_bmod, ZMod.val_intCast, Int.emod_bmod]
  refine Int.bmod_eq_of_le_mul_two ?_ ?_ <;> push_cast <;> linarith [le_abs_self z, neg_abs_le z]

theorem _root_.QL.IsBasis.pr_xLaw_tail (hb : IsBasis b X) (hr : 0 < r) (hk : k ≤ n) {t : ℝ}
    (ht : (√(2 * π))⁻¹ ≤ t) : (pointGaussian b r).prob {y | t * √n * r ≤ ‖latticePoint b y‖} ≤ tailFn t ^ n := by
  have h := gaussianWeight_tail hb.isLat hr (hb.latticeRank_eq.trans_le hk) ht 0
  rw [show {y | t * √n * r ≤ ‖latticePoint b y‖} = latticePoint b ⁻¹' {x | t * √n * r ≤ ‖x‖} from rfl, ← PMF.pr_map,
    hb.xLaw_map hr, pr_cosetLaw hb.isLat hr, div_le_iff₀ (rhoCoset_pos hb.isLat hr 0), rhoCoset_zero]
  exact h

/-- «The convolution»: all nonzero vectors of `𝔾^* = RX` have norm at least `4 √n r`. -/
private theorem Fine.le_norm (fine : Fine b l n r) (hb : IsBasis b X) (hk : 1 ≤ k) {y : F} (hy : y ∈ X) (ne : y ≠ 0) :
    4 * √n * r ≤ 2 ^ l * ‖y‖ := by
  obtain ⟨j, first_minimum⟩ := hb.exists_inv_dual_le hk
  have dual_pos := norm_pos_iff.2 (hb.dual.indep.ne_zero j)
  calc 4 * √n * r ≤ 2 ^ l * ‖dualFamily b j‖⁻¹ := (le_mul_inv_iff₀ dual_pos).2 (fine j)
    _ ≤ 2 ^ l * ‖y‖ := by grw [first_minimum, lam_one_le hy ne]

/-- `ρ_a(RX ∖ 0) ≤ 1.01 e^(-cn)` if `t a ≤ 4r` and `𝔅(t) ≤ e^(-c)`, by Fact 2.3 (b). -/
private theorem Fine.mass_le (fine : Fine b l n r) (hb : IsBasis b X) (hk : 1 ≤ k) (hn : k ≤ n) (hn' : 8 ≤ n)
    {a t c : ℝ} (ha : 0 < a) (ht : 1 ≤ t) (h : t * a ≤ 4 * r) (tail : tailFn t ≤ exp (-c)) (hc : 1 ≤ c) :
    gaussianMass (a / 2 ^ l) (X : Set F) - 1 ≤ 1.01 * exp (-c * n) := by
  rw [← gaussianMass_diff_zero hb.isLat (by positivity)]
  refine (gaussianMass_diff_le_of_le_norm hb.isLat (by positivity) (hk.trans hn) (hb.latticeRank_eq.trans_le hn)
    (Step.inv_sqrt_two_pi_lt_one.trans_le ht) fun y hy ne => ?_).trans
      (Step.tail_div_le (zero_le_one.trans ht) tail hc hn').2
  rw [← mul_div_assoc, div_le_iff₀' (by positivity), mul_right_comm]
  grw [h, ← fine.le_norm hb hk hy ne, mul_right_comm]

/-- The vector `y` is recovered from its coset unless `|⟨b_j^*, y⟩| ≥ R/2` for some `j`; in that case `‖y‖ ≥ 2 √n r`,
which has probability at most `e^(-10n)`. -/
private theorem Fine.tv_centered_le (fine : Fine b l n r) (hb : IsBasis b X) (hr : 0 < r) (hn : k ≤ n) (hn' : 8 ≤ n) :
    (((pointGaussian b r).map (residueOf (2 ^ l))).map fun y j => centered (y j)).totalVariation (pointGaussian b r) ≤
      exp (-10 * n) := by
  have coefficient (y : Coefficients k) (j) : ⟪dualFamily b j, latticePoint b y⟫_ℝ = y j := by
    simp [latticePoint_eq_sum_cast ℝ, inner_sum, real_inner_smul_right, inner_dualFamily hb.indep]
  have long (y : Coefficients k) (j) (large : 2 ^ l ≤ 2 * |⟪dualFamily b j, latticePoint b y⟫_ℝ|) :
      2 * √n * r ≤ ‖latticePoint b y‖ :=
    le_of_mul_le_mul_left (a := ‖dualFamily b j‖)
      (by linarith [fine j, abs_real_inner_le_norm (dualFamily b j) (latticePoint b y)])
      (norm_pos_iff.2 (hb.dual.indep.ne_zero j))
  have rare : (pointGaussian b r).prob {y | 2 * √n * r ≤ ‖latticePoint b y‖} ≤ exp (-10 * n) :=
    (hb.pr_xLaw_tail hr hn (Step.inv_sqrt_two_pi_lt_one.le.trans one_le_two)).trans
      (Step.tail_div_le zero_le_two Step.tailFn_two_le (by norm_num) hn').1
  rw [PMF.map_comp]
  conv_lhs => enter [2]; rw [← (pointGaussian b r).map_id]
  refine (PMF.tv_map_map_le_pr _ fun y _ short => ?_).trans rare
  refine funext fun j => centered_intCast (lt_of_not_ge fun large => short (long y j ?_))
  rw [coefficient]
  exact_mod_cast large

/-- `ψ(e) = ρ_(√2 τ)(e) / ρ_τ(𝔾)^(1/2)` -/
@[expose] noncomputable def psi (b : Fin k → F) (l : ℕ) (τ : ℝ) (e : Coefficients k) : ℝ :=
  √((gridGaussian b l τ).real e)

/-- `T(e) = ∑_(w ∈ X^*) ψ(e + w)`, on the cosets. -/
@[expose] noncomputable def theta (b : Fin k → F) (l : ℕ) (τ : ℝ) : Coset k l → ℝ := Regev.per (2 ^ l) (psi b l τ)

variable {τ : ℝ}

theorem _root_.QL.IsBasis.psi_eq (hb : IsBasis b X) (hτ : 0 < τ) (e) :
    psi b l τ e = gaussianWeight (√2 * τ) (gridPoint b l e) /
      √(gaussianMass τ (↑((2 ^ l : ℝ)⁻¹ • Euclid.dual X) : Set F)) := by
  rw [psi, ← xLaw_grid, (hb.grid l).xLaw_real hτ, latPoint_grid, ← gaussianWeight_sqrt_two_sq, sqrt_div (sq_nonneg _),
    sqrt_sq (gaussianWeight_pos ..).le]

theorem _root_.QL.IsBasis.summable_psi (hb : IsBasis b X) (hτ : 0 < τ) : Summable (psi b l τ) := by
  simpa only [funext (hb.psi_eq hτ), latPoint_grid] using
    ((hb.grid l).hasSum_rho₀ (s := √2 * τ) (by positivity)).summable.div_const _

theorem _root_.QL.IsBasis.theta_eq (hb : IsBasis b X) (hτ : 0 < τ) (c) : theta b l τ c =
    Regev.per (2 ^ l) (fun e => gaussianWeight (√2 * τ) (gridPoint b l e)) c /
      √(gaussianMass τ (↑((2 ^ l : ℝ)⁻¹ • Euclid.dual X) : Set F)) := by
  simp only [theta, Regev.per, hb.psi_eq hτ, tsum_div_const]

/-- The equality `‖T‖² = ρ_(2τ)(X^*)` of (19.2). -/
theorem _root_.QL.IsBasis.sum_theta_sq (hb : IsBasis b X) (hτ : 0 < τ) (hl : 1 ≤ l) :
    ∑ c, theta b l τ c ^ 2 = gaussianMass (2 * τ) (Euclid.dual X : Set F) := by
  have h := (hb.grid l).sum_per_sq hτ hl
  have m := gaussianMass_pos (hb.grid l).isLat hτ
  rw [gaussianMass_scale (by positivity) _ (2 * τ / 2 ^ l), mul_div_cancel₀ _ (by positivity)] at h
  simp only [latPoint_grid] at h
  simp only [hb.theta_eq hτ, div_pow, sq_sqrt m.le, ← Finset.sum_div, h, mul_div_cancel_left₀ _ m.ne']

theorem _root_.QL.IsBasis.sum_theta_sq_pos (hb : IsBasis b X) (hτ : 0 < τ) (hl : 1 ≤ l) :
    0 < ∑ c, theta b l τ c ^ 2 :=
  hb.sum_theta_sq hτ hl ▸ gaussianMass_pos hb.dual.isLat (by positivity)

/-- PAPER. P02 after Algorithm 19.5: the Fourier transform of `T` is proportional to the restriction of that of `ψ`; the
two functions are written out. -/
theorem _root_.QL.IsBasis.dft_theta (hb : IsBasis b X) (hτ : 0 < τ) (y : Coefficients k) :
    (fourierMatrix (2 ^ l) (Fin k) *ᵥ fun c : Coset k l =>
      ((∑' e : residueOf (2 ^ l) ⁻¹' {c}, √((gridGaussian b l τ).real e) : ℝ) : ℂ))
        (residueOf (2 ^ l) y) = ((√(2 ^ l) : ℝ) : ℂ)⁻¹ ^ k *
      ∑' e, √((gridGaussian b l τ).real e) * Complex.exp (-2 * π * Complex.I * ⟪latticePoint b y, gridPoint b l e⟫_ℝ) :=
  hb.fourierMatrix_per_apply (hb.summable_psi hτ) y

/-- The unit vector `‖T‖⁻¹ ∑_c T(c) |c⟩`. -/
@[expose] noncomputable def unitTheta (b : Fin k → F) (l : ℕ) (τ : ℝ) (c : Coset k l) : ℝ :=
  theta b l τ c / √(∑ c, theta b l τ c ^ 2)

theorem _root_.QL.IsBasis.nsq_unitTheta (hb : IsBasis b X) (hτ : 0 < τ) (hl : 1 ≤ l) :
    nsq (fun c => (unitTheta b l τ c : ℂ)) = 1 := by
  have := hb.sum_theta_sq_pos hτ hl
  simp only [nsq, unitTheta, Complex.norm_real, norm_eq_abs, sq_abs, div_pow, sq_sqrt this.le, ← Finset.sum_div,
    div_self this.ne']

/-- «The Fourier transform»: the transform of `T/‖T‖` is `T'/‖T'‖`. -/
private theorem fourierMatrix_unitTheta (hb : IsBasis b X) (hr : 0 < r) :
    (fourierMatrix (2 ^ l) (Fin k) *ᵥ fun c => (unitTheta b l (1 / (2 * r)) c : ℂ)) =
      Regev.normed fun y => ((Regev.per (2 ^ l) (fun x => gaussianWeight (√2 * r) (latticePoint b x)) y : ℝ) : ℂ) := by
  obtain ⟨κ, κ_pos, poisson⟩ := hb.fourierMatrix_per (l := l) hr
  have τ_pos : 0 < 1 / (2 * r) := by positivity
  have mass_pos := sqrt_pos.2 (gaussianMass_pos (hb.grid l).isLat τ_pos)
  have unit : (fun c => (unitTheta b l (1 / (2 * r)) c : ℂ)) =
      Regev.normed fun c =>
        ((Regev.per (2 ^ l) (fun e => gaussianWeight (√2 * (1 / (2 * r))) (gridPoint b l e)) c : ℝ) : ℂ) := by
    rw [← Regev.normed_smul _ (inv_pos.2 mass_pos)]
    refine (Regev.normed_ofReal _).symm.trans (congrArg _ (funext fun c => ?_))
    rw [hb.theta_eq τ_pos, div_eq_inv_mul, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  refine .trans ?_ (Regev.normed_smul _ κ_pos)
  rw [unit, ← poisson, Regev.normed, Regev.normed, mulVec_smul, knorm_mulVec_of_isometry _ (fourierMatrix_isometry _)]

/-- «The Fourier transform»: the outcome on `ϑ`. -/
private theorem Fine.fourier (fine : Fine b l n r) (hb : IsBasis b X) (hk : 1 ≤ k) (hn : k ≤ n) (hn' : 8 ≤ n)
    (hl : 1 ≤ l) (hr : 0 < r) :
    ((born (fourierMatrix (2 ^ l) (Fin k) *ᵥ fun c => (unitTheta b l (1 / (2 * r)) c : ℂ))).map fun y j =>
      centered (y j)).totalVariation
      (pointGaussian b r) ≤ 1.01 * exp (-5 * n) + exp (-10 * n) := by
  have mass : gaussianMass (2 * r / 2 ^ l) (X : Set F) - 1 ≤ 1.01 * exp (-10 * n) :=
    fine.mass_le hb hk hn hn' (by positivity) one_le_two (le_of_eq (by ring)) Step.tailFn_two_le (by norm_num)
  have overlap : 1 - 1.01 * exp (-10 * n) ≤ 1 / gaussianMass (2 * r / 2 ^ l) (X : Set F) := by
    linarith [Step.two_sub_le (gaussianMass_pos (s := 2 * r / 2 ^ l) hb.isLat (by positivity))]
  have coset : (born (fourierMatrix (2 ^ l) (Fin k) *ᵥ fun c => (unitTheta b l (1 / (2 * r)) c : ℂ))).totalVariation
      ((pointGaussian b r).map (residueOf (2 ^ l))) ≤ 1.01 * exp (-5 * n) := by
    have square : (1.01 * exp (-5 * n : ℝ)) ^ 2 = 1.01 ^ 2 * exp (-10 * n) := by logs
    rw [fourierMatrix_unitTheta hb hr]
    exact (hb.tv_born_per_le hr hl).trans (sqrt_le_iff.2 ⟨by positivity, by linarith [exp_pos (-10 * n : ℝ)]⟩)
  exact (PMF.tv_triangle ..).trans (add_le_add ((PMF.tv_map_le ..).trans coset) (fine.tv_centered_le hb hr hn hn'))

/-- The state `∑_e ψ(e) |e⟩` of the error register. -/
@[expose] noncomputable def gaussState (b : Fin k → F) (l : ℕ) (τ : ℝ) : L2 (Coefficients k) :=
  .mk (squareRootState (gridGaussian b l τ)) (hasSum_norm_root_sq _).summable

omit [FiniteDimensional ℝ F] in
/-- Algorithm 19.5: `ψ` is a unit vector. -/
theorem norm_gaussState (b : Fin k → F) (l : ℕ) (τ : ℝ) : ‖gaussState b l τ‖ = 1 :=
  L2.norm_eq_one (hasSum_norm_root_sq _)

/-- PAPER. P02 Algorithm 19.5: `τ = 1/(2r) ≤ s`. -/
theorem tau_le (hs : 0 < s) (hr : 1 / (2 * s) ≤ r) : 1 / (2 * r) ≤ s := by logs

/-- PAPER. P02 Appendix B.1: `s₂ ≥ (√3/2) s ≥ √3/(2r)` for `r ≥ 1/s`. -/
theorem le_shift_width (hs : 0 < s) (hr : 1 / s ≤ r) :
    √3 / 2 * s ≤ √(s ^ 2 - (1 / (2 * r)) ^ 2) ∧ √3 / (2 * r) ≤ √3 / 2 * s := by
  have tau_sq : (1 / (2 * r)) ^ 2 ≤ s ^ 2 / 4 := by logs
  exact ⟨le_sqrt_of_sq_le (by logs [(√3 / 2 * s) ^ 2 = 3 / 4 * s ^ 2]), by logs⟩

omit [FiniteDimensional ℝ F] in
/-- PAPER. P02 Appendix B.1: `τ R = R/(2r) ≥ 2 √n max_j ‖b_j^*‖`. -/
theorem Fine.le_tau_mul (fine : Fine b l n r) (hr : 0 < r) (j) :
    1 / (2 * r) * 2 ^ l = 2 ^ l / (2 * r) ∧ 2 * √n * ‖dualFamily b j‖ ≤ 2 ^ l / (2 * r) :=
  ⟨by ring, (le_div_iff₀ (by positivity)).2 (by linarith [fine j])⟩

omit [FiniteDimensional ℝ F] in
/-- PAPER. P02 Appendix B.1: the vectors of the basis `R⁻¹ (b_j^*)` of `𝔾` have norm at most `s₂ / (2 √n)`. Only
(Discretization) for some `r' ∈ [1/s, r]` is needed; in print `r' = r`. -/
theorem Fine.norm_grid_le {r' : ℝ} (fine : Fine b l n r') (hn : 1 ≤ n) (hs : 0 < s) (hr : 1 / s ≤ r') (le : r' ≤ r)
    (j) : ‖(2 ^ l : ℝ)⁻¹ • dualFamily b j‖ ≤ √(s ^ 2 - (1 / (2 * r)) ^ 2) / (2 * √n) := by
  have r_pos : 0 < r' := (one_div_pos.2 hs).trans_le hr
  rw [norm_smul, norm_inv, norm_pow, norm_ofNat]
  grw [← (le_shift_width hs (hr.trans le)).1, ← (le_shift_width hs hr).2]
  logs [(fine.le_tau_mul r_pos j).2, 1 ≤ √3]

/-- «The convolution»: the sum of samples from `D_(𝔾, τ)` and `D_(𝔾, s₂)` is nearly a sample from `D_(𝔾, s)`. -/
private theorem Fine.mul_ex_le_conv (fine : Fine b l n r) (hb : IsBasis b X) (hk : 1 ≤ k) (hn : k ≤ n) (hn' : 8 ≤ n)
    (hs : 0 < s) (hr : 1 / s ≤ r) {p : Coefficients k → ℝ} (hp : ∀ y, p y ∈ Set.Icc (0 : ℝ) 1) :
    (1 - exp (-6 * n)) * (gridGaussian b l s).expectation p ≤
      (gridGaussian b l √(s ^ 2 - (1 / (2 * r)) ^ 2)).expectation fun x =>
        (gridGaussian b l (1 / (2 * r))).expectation fun z => p (z + x) := by
  have hR : (0 : ℝ) < 2 ^ l := by positivity
  have r_pos : 0 < r := (one_div_pos.2 hs).trans_le hr
  have s₂_ge := (le_shift_width hs hr).1
  set τ := 1 / (2 * r) with hτ
  set s₂ := √(s ^ 2 - τ ^ 2)
  have τ_pos : 0 < τ := by positivity
  have s₂_pos : 0 < s₂ := lt_of_lt_of_le (by positivity) s₂_ge
  have widths : s ^ 2 = τ ^ 2 + s₂ ^ 2 := by rw [sq_sqrt (sqrt_pos.1 s₂_pos).le, add_sub_cancel]
  have s₃_ge : √3 / 2 * τ ≤ τ * s₂ / s := by
    rw [le_div_iff₀ hs, mul_right_comm, mul_comm τ]
    gcongr
  have inv_s₃_le : (τ * s₂ / s)⁻¹ ≤ 4 * r / √3 :=
    (inv_anti₀ (by positivity) s₃_ge).trans_eq (by rw [hτ]; field)
  have mass : gaussianMass (τ * s₂ / s)⁻¹ ((Euclid.dual ((2 ^ l : ℝ)⁻¹ • Euclid.dual X) : Set F) \ {0}) ≤
      1.01 * exp (-7 * n) := by
    rw [gaussianMass_dual_inv_smul hR, hb.isLat.dual_dual, gaussianMass_diff_zero hb.isLat (by positivity)]
    exact fine.mass_le hb hk hn hn' (by positivity) (one_le_sqrt.2 (by norm_num))
      ((le_div_iff₀' (by positivity)).1 inv_s₃_le) Step.tailFn_sqrt_three_le (by norm_num)
  have mass_lt : 1.01 * exp (-7 * n : ℝ) < 1 := by interval
  have conv := (hb.grid l).mul_ex_le_conv τ_pos s₂_pos hs widths mass mass_lt hp
  simp only [xLaw_grid] at conv
  exact (mul_le_mul_of_nonneg_right (Step.ratio_ge hn')
    (tsum_nonneg fun y => mul_nonneg (PMF.real_nonneg ..) (hp y).1)).trans conv

namespace Decoder

variable {Z : Type} [Fintype Z] [DecidableEq Z] (D : Decoder k l Z)

/-- `Ω_(x₀)` -/
@[expose] noncomputable def omega (b : Fin k → F) (r : ℝ) (x₀ : Coefficients k) : L2 (Coefficients k × Coset k l × Z) :=
  (D.shift x₀).uncompute (gaussState b l (1 / (2 * r)))

omit [FiniteDimensional ℝ F] in
theorem norm_fourier_omega (b : Fin k → F) (r : ℝ) (x₀) : ‖fourier k l Z (D.omega b r x₀)‖ = 1 :=
  D.norm_uncompute x₀ (norm_gaussState ..)

omit [FiniteDimensional ℝ F] in
theorem runs_eq (b : Fin k → F) (s : ℝ) {N : ℕ} (r : Fin N → ℝ) : D.runs b s r =
    ((PMF.pi fun j => shiftLaw b l s (r j)).bind fun x =>
      L2.law (L2.tensor fun j => fourier k l Z (D.omega b (r j) (x j)))
      (L2.norm_tensor fun j => D.norm_fourier_omega b (r j) (x j))).map fun z j => read (z j) := by
  rw [PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun x =>
    measure_eq_map (ψ := L2.tensor fun j => fourier k l Z (D.omega b (r j) (x j))) (L2.law_apply _ _) _)

omit [FiniteDimensional ℝ F] in
theorem qsample_eq (b : Fin k → F) (s r : ℝ) :
    D.qsample b s r = ((shiftLaw b l s r).bind fun x => L2.law _ (D.norm_fourier_omega b r x)).map read := by
  rw [PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun x => D.measured_eq x (norm_gaussState b l (1 / (2 * r))))

omit [FiniteDimensional ℝ F] in
/-- The outputs are independent: the first claim of Theorem 19.6 (b). -/
theorem runs_eq_pi (b : Fin k → F) (s : ℝ) {N : ℕ} (r : Fin N → ℝ) :
    D.runs b s r = PMF.pi fun j => D.qsample b s (r j) := by
  simp only [qsample_eq, ← PMF.map_pi, PMF.pi_bind, runs_eq]
  exact congrArg _ (congrArg _ (funext fun x => L2.law_tensor _))

/-- `⟨ϑ, Ω_(x₀)⟩ ≥ ‖T‖⁻¹ ∑_e ψ(e)² p(e + x₀)` -/
theorem le_norm_inner (hb : IsBasis b X) (τ0 : 0 < τ) (hl : 1 ≤ l) (h) (x : Coefficients k) :
    (√(∑ c, theta b l τ c ^ 2))⁻¹ *
      ((gridGaussian b l τ).expectation fun e => (D.law (residueOf (2 ^ l) (e + x))).real (e + x)) ≤
      ‖⟪D.clean (fun c => unitTheta b l τ c) h, (D.shift x).uncompute (gaussState b l τ)⟫_ℂ‖ := by
  have t0 : 0 < √(∑ c, theta b l τ c ^ 2) := sqrt_pos.2 (hb.sum_theta_sq_pos τ0 hl)
  have p01 (y) : (D.law (residueOf (2 ^ l) y)).real y ∈ Set.Icc (0 : ℝ) 1 := ⟨PMF.real_nonneg .., PMF.real_le_one ..⟩
  refine le_trans ?_ ((le_abs_self _).trans_eq ((Complex.norm_real _).symm.trans (congrArg norm
    (D.inner_clean x (unitTheta b l τ) h (psi b l τ) _).symm)))
  have T1 (c) : unitTheta b l τ c ≤ 1 := (div_le_one t0).2 (le_sqrt_of_sq_le
    (Finset.single_le_sum (f := fun c => theta b l τ c ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)))
  have T0 (c) : 0 ≤ unitTheta b l τ c := div_nonneg (Regev.per_nonneg _ (fun _ => sqrt_nonneg _) c) t0.le
  have ψ0 (e) : 0 ≤ psi b l τ e := sqrt_nonneg _
  have left := (PMF.Bdd.of_mem_Icc fun e => p01 (e + x)).hasEx (μ := gridGaussian b l τ)
  have right : Summable fun e => psi b l τ e * unitTheta b l τ (residueOf (2 ^ l) e) *
      (D.law (residueOf (2 ^ l) (e + x))).real (e + x) := by
    refine (hb.summable_psi (l := l) τ0).of_nonneg_of_le
      (fun e => mul_nonneg (mul_nonneg (ψ0 e) (T0 _)) (p01 _).1) fun e => ?_
    exact (mul_le_of_le_one_right (mul_nonneg (ψ0 e) (T0 _)) (p01 _).2).trans (mul_le_of_le_one_right (ψ0 e) (T1 _))
  rw [PMF.expectation, ← tsum_mul_left]
  refine (left.mul_left _).tsum_le_tsum (fun e => ?_) right
  rw [← mul_assoc, ← mul_self_sqrt (PMF.real_nonneg _ e), unitTheta, ← mul_div_assoc, div_eq_inv_mul]
  gcongr _ * (_ * ?_) * _
  exacts [ψ0 e, Regev.le_per _ (hb.summable_psi τ0) ψ0 e]

/-- On `ϑ` step 3 returns a sample from `D_(X, r)`, up to a small error. -/
theorem tv_clean_le (fine : Fine b l n r) (hb : IsBasis b X) (hk : 1 ≤ k) (hn : k ≤ n) (hn' : 8 ≤ n) (hl : 1 ≤ l)
    (r0 : 0 < r) (h h') :
    ((L2.law (fourier k l Z (D.clean (fun c => unitTheta b l (1 / (2 * r)) c) h)) h').map read).totalVariation
      (pointGaussian b r) ≤
      exp (-2 * n) := by
  have near := fine.fourier hb hk hn hn' hl r0
  rw [← D.law_clean _ h h', PMF.map_comp] at near
  have sum_le : 1.01 * exp (-5 * n : ℝ) + exp (-10 * n) ≤ exp (-2 * n) := by logs
  exact near.trans sum_le

variable (hb : IsBasis b X) (hk : 1 ≤ k) (hn : k ≤ n) (hn' : 8 ≤ n) (hl : 1 ≤ l) (hs : 0 < s) (hS : 0 < D.success b s)
include hb hk hn hn' hl hs hS

omit hb hk hn hn' hl hs hS in
/-- PAPER. P02 (19.2); the periodization `T(c) = ∑_(e ∈ c) ψ(e)` is written out. -/
theorem sum_theta_sq_le (hb : IsBasis b X) (hl : 1 ≤ l) (hs : 0 < s) (hS : 0 < D.success b s) (hr : 1 / s ≤ r) :
    ∑ c, (∑' e : residueOf (2 ^ l) ⁻¹' {c}, √((gridGaussian b l (1 / (2 * r))).real e.1)) ^ 2 =
        gaussianMass (1 / r) (Euclid.dual X : Set F) ∧
      gaussianMass (1 / r) (Euclid.dual X : Set F) ≤ gaussianMass s (Euclid.dual X : Set F) ∧
      gaussianMass s (Euclid.dual X : Set F) ≤ 1 / D.success b s := by
  have r_pos : 0 < r := (one_div_pos.2 hs).trans_le hr
  refine ⟨?_, gaussianMass_mono_width hb.dual.isLat (by positivity) ((one_div_le r_pos hs).2 hr),
    D.rhoSet_dual_le hb hs hS⟩
  have width : 2 * (1 / (2 * r)) = 1 / r := by field_simp
  exact width ▸ hb.sum_theta_sq (τ := 1 / (2 * r)) (by positivity) hl

/-- The fidelity `⟨ϑ|A|ϑ⟩` of the state after step 2, a mixture over `x₀`, with `ϑ`. -/
theorem le_fidelity (hr : 1 / s ≤ r) (fine : Fine b l n r) (h) : 1 - (3 * (1 - D.success b s) + 2 * exp (-6 * n)) ≤
    L2.fidelity (shiftLaw b l s r) (D.omega b r) (D.clean (fun c => unitTheta b l (1 / (2 * r)) c) h) := by
  have r_pos : 0 < r := (one_div_pos.2 hs).trans_le hr
  rw [shiftLaw, ite_eq_right (lt_of_lt_of_le (by positivity) (le_shift_width hs hr).1).ne']
  unfold omega
  set τ := 1 / (2 * r)
  have τ_pos : 0 < τ := by positivity
  set s₂ := √(s ^ 2 - τ ^ 2)
  set S := D.success b s
  set normT := √(∑ c, theta b l τ c ^ 2)
  have normT_pos : 0 < normT := sqrt_pos.2 (hb.sum_theta_sq_pos τ_pos hl)
  have normT_sq_le : normT ^ 2 ≤ 1 / S := by
    obtain ⟨mass, width, success⟩ := D.sum_theta_sq_le hb hl hs hS hr
    rw [sq_sqrt (by positivity)]
    exact mass.trans_le (width.trans success)
  set p : Coefficients k → ℝ := fun y => (D.law (residueOf (2 ^ l) y)).real y
  have hp (y) : p y ∈ Set.Icc (0 : ℝ) 1 := ⟨PMF.real_nonneg .., PMF.real_le_one ..⟩
  set shifted : Coefficients k → ℝ := fun x => (gridGaussian b l τ).expectation fun e => p (e + x)
  set overlap : Coefficients k → ℝ := fun x =>
    ‖⟪D.clean (fun c => unitTheta b l τ c) h, (D.shift x).uncompute (gaussState b l τ)⟫_ℂ‖
  have le_overlap (x) : normT⁻¹ * shifted x ≤ overlap x := D.le_norm_inner hb τ_pos hl h x
  have overlap_le (x) : |overlap x| ≤ 1 := by
    rw [abs_norm]
    exact (norm_inner_le_norm ..).trans (by rw [norm_clean, LinearIsometry.norm_map, norm_gaussState, one_mul])
  have bounded : PMF.Bdd overlap := .of_abs_le overlap_le
  have bounded' : PMF.Bdd shifted := .of_mem_Icc fun _ => PMF.ex_mem_Icc _ fun _ => hp _
  have convolution : (1 - exp (-6 * n)) * S ≤ (gridGaussian b l s₂).expectation shifted :=
    fine.mul_ex_le_conv hb hk hn hn' hs hr hp
  have factor_nonneg : 0 ≤ 1 - exp (-6 * n : ℝ) := by interval
  have mean_nonneg : 0 ≤ (gridGaussian b l s₂).expectation shifted := le_trans (by positivity) convolution
  calc 1 - (3 * (1 - S) + 2 * exp (-6 * n)) ≤ S ^ 3 * (1 - 2 * exp (-6 * n)) :=
        Step.cube_mul_ge hS.le (succProb_mem b s D.law).2 (exp_pos _).le
    _ ≤ ((1 - exp (-6 * n)) * S) ^ 2 * S := by nlinarith [mul_nonneg (pow_pos hS 3).le (sq_nonneg (exp (-6 * n : ℝ)))]
    _ ≤ (gridGaussian b l s₂).expectation shifted ^ 2 * S := by gcongr
    _ ≤ (gridGaussian b l s₂).expectation shifted ^ 2 / normT ^ 2 := by
        rw [div_eq_mul_inv]
        gcongr
        rwa [le_inv_comm₀ hS (by positivity), ← one_div]
    _ ≤ (gridGaussian b l s₂).expectation overlap ^ 2 := by
        have mean := (gridGaussian b l s₂).ex_le_ex fun x _ => le_overlap x
        rw [PMF.ex_const_mul, inv_mul_eq_div] at mean
        exact (div_pow ..).ge.trans (pow_le_pow_left₀ (by positivity) mean 2)
    _ ≤ _ := (gridGaussian b l s₂).sq_ex_le

/-- The bound that the proof of Theorem 19.6 (b) gives. -/
theorem tv_runs_le {N : ℕ} {r : Fin N → ℝ} (hr : ∀ j, 1 / s ≤ r j) (fine : ∀ j, Fine b l n (r j)) :
    (D.runs b s r).totalVariation (PMF.pi fun j => pointGaussian b (r j)) ≤
      √(3 * (1 - D.success b s) * N) + 2 * N * exp (-2 * n) := by
  have r0 (j) : 0 < r j := (one_div_pos.2 hs).trans_le (hr j)
  have u (j) := hb.nsq_unitTheta (l := l) (τ := 1 / (2 * r j)) (by have := r0 j; positivity) hl
  let ϑ (j) := fourier k l Z (D.clean _ (u j))
  have nϑ (j) : ‖ϑ j‖ = 1 := (LinearIsometry.norm_map ..).trans (D.norm_clean ..)
  have f0 : 0 ≤ 1 - D.success b s := sub_nonneg.2 (succProb_mem b s D.law).2
  have several_runs : (D.runs b s r).totalVariation (PMF.pi fun j => (L2.law (ϑ j) (nϑ j)).map read) ≤
      √(3 * (1 - D.success b s) * N) + N * exp (-2 * n) := by
    rw [runs_eq, ← PMF.map_pi, ← L2.law_tensor nϑ]
    refine (PMF.tv_map_le ..).trans ((L2.tv_le_sqrt_fidelity ..).trans (sqrt_le_iff.2 ⟨by positivity, ?_⟩))
    have product : 1 - N * (3 * (1 - D.success b s) + 2 * exp (-6 * n)) ≤ L2.fidelity
        (PMF.pi fun j => shiftLaw b l s (r j)) (fun x => L2.tensor fun j => fourier k l Z (D.omega b (r j) (x j)))
        (L2.tensor ϑ) := by
      rw [L2.fidelity_tensor _ fun j x => fourier k l Z (D.omega b (r j) x)]
      simpa only [Finset.card_fin] using Finset.one_sub_card_mul_le_prod (s := .univ)
        (fun j _ => L2.fidelity_mem (shiftLaw b l s (r j)) (D.norm_fourier_omega b (r j)) (nϑ j)) fun j _ =>
        (D.le_fidelity hb hk hn hn' hl hs hS (hr j) (fine j) (u j)).trans_eq (L2.fidelity_map ..).symm
    have error_le : (N : ℝ) * (2 * exp (-6 * n)) ≤ (N * exp (-2 * n)) ^ 2 := by logs [N ≤ N ^ 2]
    have cross : 0 ≤ 2 * √(3 * (1 - D.success b s) * N) * (N * exp (-2 * n)) := by positivity
    rw [add_sq, sq_sqrt (mul_nonneg (mul_nonneg zero_le_three f0) N.cast_nonneg)]
    linarith
  have fourier_transform (j) : ((L2.law (ϑ j) (nϑ j)).map read).totalVariation (pointGaussian b (r j)) ≤ exp (-2 * n) :=
    D.tv_clean_le (fine j) hb hk hn hn' hl (r0 j) (u j) (nϑ j)
  have sum_le := (PMF.tv_pi_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => fourier_transform j)
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at sum_le
  linarith [PMF.tv_triangle (D.runs b s r) (PMF.pi fun j => (L2.law (ϑ j) (nϑ j)).map read)
    (PMF.pi fun j => pointGaussian b (r j))]

/-- The bound of Theorem 19.6 (b) leaves room for the errors of the finite-precision version (Appendix B.1). -/
theorem tv_runs_add_le {N : ℕ} {r : Fin N → ℝ} (hr : ∀ j, 1 / s ≤ r j) (fine : ∀ j, Fine b l n (r j)) :
    (D.runs b s r).totalVariation (PMF.pi fun j => pointGaussian b (r j)) + N * (exp (-n) + 4 * 2⁻¹ ^ (2 * n)) ≤
      √(3 * (1 - D.success b s) * N) + N * 2⁻¹ ^ n := by
  linarith [mul_le_mul_of_nonneg_left (Step.errors_le hn') N.cast_nonneg, D.tv_runs_le hb hk hn hn' hl hs hS hr fine]

omit hb hk hn hn' hl hs hS [FiniteDimensional ℝ F] in
/-- The errors of independent runs add up. -/
theorem tv_pi_runs_le {N : ℕ} {r : Fin N → ℝ} {μ : Fin N → PMF (Coefficients k)} {ε : ℝ}
    (hμ : ∀ j, (μ j).totalVariation (D.qsample b s (r j)) ≤ ε) : (PMF.pi μ).totalVariation (D.runs b s r) ≤ N * ε := by
  simpa [runs_eq_pi] using (PMF.tv_pi_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => hμ j)

omit hb hk hn hn' hl hs hS in
/-- PAPER. P02 Theorem 19.6 (b); P03 Theorem 2.6 (b). The last part is the same bound for the finite-precision version,
P03 Section 2.4; P02 Appendix B.1: the law `μ j` of a run of this version is near the law of the exact run. -/
theorem runs_law (D : Decoder k l Z) (hb : IsBasis b X) (hk : 1 ≤ k) (hn : k ≤ n) (hn' : 8 ≤ n) (hl : 1 ≤ l)
    (hs : 0 < s) (hS : 0 < D.success b s) {N : ℕ} {r : Fin N → ℝ} (hr : ∀ j, 1 / s ≤ r j)
    (fine : ∀ j, Fine b l n (r j)) :
    (D.runs b s r = PMF.pi fun j => D.qsample b s (r j)) ∧
      (D.runs b s r).totalVariation (PMF.pi fun j => pointGaussian b (r j)) ≤
        √(3 * (1 - D.success b s) * N) + N * 2⁻¹ ^ n ∧
      ∀ μ : Fin N → PMF (Coefficients k),
        (∀ j, (μ j).totalVariation (D.qsample b s (r j)) ≤ exp (-n) + 4 * 2⁻¹ ^ (2 * n)) →
        (PMF.pi μ).totalVariation (PMF.pi fun j => pointGaussian b (r j)) ≤
          √(3 * (1 - D.success b s) * N) + N * 2⁻¹ ^ n := by
  have room := D.tv_runs_add_le hb hk hn hn' hl hs hS hr fine
  have errors_nonneg : (0 : ℝ) ≤ N * (exp (-n) + 4 * 2⁻¹ ^ (2 * n)) := by positivity
  refine ⟨D.runs_eq_pi b s r, by linarith, fun μ near => ?_⟩
  linarith [D.tv_pi_runs_le near, PMF.tv_triangle (PMF.pi μ) (D.runs b s r) (PMF.pi fun j => pointGaussian b (r j))]

end Decoder

/-- Corollary 19.7, first claim, for QSample and for its finite-precision version. -/
theorem Decoder.le_pr_short {Z : Type} [Fintype Z] [DecidableEq Z] (D : Decoder k l Z) (hb : IsBasis b X) (hk : 1 ≤ k)
    (hn : k ≤ n) (hn' : 16 ≤ n) (hl : 1 ≤ l) (hs : 0 < s) (hf : 1 - D.success b s ≤ 0.003) (fine : Fine b l n (√2 / s))
    {μ : PMF (Coefficients k)} (hμ : D.NearQ b n s (√2 / s) μ) {V' : Submodule ℝ F} (hV : V' < linearSpan X) :
    0.15 ≤ μ.prob {y | latticePoint b y ∉ V' ∧ ‖latticePoint b y‖ ≤ √(2 * n) / s} := by
  have hS : 0 < D.success b s := by linarith
  have r0 : 0 < √2 / s := by positivity
  obtain ⟨-, -, finite⟩ := D.runs_law hb hk hn (by omega) hl hs hS (r := fun _ : Fin 1 => √2 / s)
    (fun _ => by gcongr; exact one_le_sqrt.2 one_le_two) fun _ => fine
  have one_run := finite (fun _ => μ) fun _ => hμ
  have transfer (A : Set (Coefficients k)) :=
    (PMF.pi fun _ : Fin 1 => pointGaussian b (√2 / s)).pr_le_add_tv (PMF.pi fun _ => μ) {x | x 0 ∈ A}
  simp only [PMF.pr_pi_eval, PMF.tv_comm (PMF.pi fun _ : Fin 1 => pointGaussian b _)] at transfer
  have failure : √(3 * (1 - D.success b s) * (1 : ℕ)) ≤ √0.009 := sqrt_le_sqrt (by push_cast; linarith)
  have error : (2⁻¹ : ℝ) ^ n ≤ 2⁻¹ ^ 16 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hn'
  have hN := hb.smul (inv_ne_zero r0.ne')
  have dual_mass : gaussianMass √2 ((Euclid.dual ((√2 / s)⁻¹ • X) : Set F) \ {0}) ≤ 0.0031 := by
    have inv_le : 1 / D.success b s ≤ 1.0031 := by logs
    rw [gaussianMass_dual_inv_smul r0, div_div_cancel₀ (by positivity), gaussianMass_diff_zero hb.dual.isLat hs]
    linarith [D.rhoSet_dual_le hb hs hS]
  have in_subspace : (pointGaussian b (√2 / s)).prob {y | latticePoint b y ∈ V'} ≤ 0.72 := by
    have proper : V'.toAffineSubspace < (linearSpan ((√2 / s)⁻¹ • X)).toAffineSubspace := by
      rw [linearSpan_smul (inv_ne_zero r0.ne') X]
      exact lt_of_le_of_ne hV.le fun e => hV.ne (Submodule.ext fun x => SetLike.ext_iff.1 e x)
    have scaled := pr_cosetLaw_affineSubspace_le hN.isLat (dual_mass.trans (by norm_num)) (zero_mem _) proper
    rw [← hN.xLaw_map one_pos, PMF.pr_map, xLaw_smul r0, mul_one] at scaled
    refine le_trans (PMF.pr_mono _ fun y hy => ?_) scaled
    rw [Set.mem_preimage, latPoint_smul]
    exact V'.smul_mem _ hy
  have long : (pointGaussian b (√2 / s)).prob {y | 1 * √n * (√2 / s) ≤ ‖latticePoint b y‖} ≤ 0.18 ^ 16 :=
    (hb.pr_xLaw_tail r0 hn Step.inv_sqrt_two_pi_lt_one.le).trans
      (by logs [tailFn_nonneg zero_le_one, tailFn_one_lt])
  have union :=
    ((pointGaussian b (√2 / s)).pr_mono (A := {y | latticePoint b y ∉ V' ∧ ‖latticePoint b y‖ ≤ √(2 * n) / s}ᶜ)
    (B := {y | latticePoint b y ∈ V'} ∪ {y | 1 * √n * (√2 / s) ≤ ‖latticePoint b y‖}) fun y hy => by
      rw [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_not, not_le, sqrt_mul zero_le_two] at hy
      exact hy.imp_right fun h => le_of_eq_of_le (by ring) h.le).trans (PMF.pr_union_le ..)
  rw [PMF.pr_compl] at union
  rw [Nat.cast_one] at one_run failure
  calc (0.15 : ℝ) ≤ 1 - 0.72 - 0.18 ^ 16 - √0.009 - 2⁻¹ ^ 16 := by interval
    _ ≤ _ := by linarith [transfer {y | latticePoint b y ∉ V' ∧ ‖latticePoint b y‖ ≤ √(2 * n) / s}]

omit [FiniteDimensional ℝ F] in
theorem Decoder.nearQ_self {Z : Type} [Fintype Z] [DecidableEq Z] (D : Decoder k l Z) (b : Fin k → F) (n : ℕ)
    (s r : ℝ) :
    D.NearQ b n s r (D.qsample b s r) :=
  (PMF.tv_self _).trans_le (by positivity)

end QL.P02
