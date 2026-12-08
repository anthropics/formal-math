/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/StirlingVert.lean — Stirling for the digamma function on vertical lines.  Target: the H-Γ field `GammaFacts.stirling`
  "μ(τ) = (1/2π) log(|τ|/2π) + O(τ⁻²)  (|τ| ≥ 1)"   [eq:mufacts]
via the COMPLEX asymptotic  ψ(w) = log w − 1/(2w) + O(1/(Im w)²)  for 0 < Re w ≤ 1,
|Im w| ≥ 1, proved from the partial-fraction series (Zeta23.DigammaSeries)
WITHOUT Euler–Maclaurin:  on each unit interval
   1/(x+w) = 1/(m+w) − (x−m)/(m+w)² + (x−m)²/((m+w)²(x+w))        (exact algebra),
so ∫_m^{m+1} dx/(x+w) = 1/(m+w) − 1/(2(m+w)²) + ε_m, |ε_m| ≤ 1/(3|m+w|²|Im w|), while the
left side is log(m+1+w) − log(m+w) (FTC for Complex.log on the slit plane) and telescopes.
-/
import Zeta23.GammaFacts.Mu
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.PSeries

noncomputable section

namespace Zeta23
namespace StirlingVert

open Complex Filter Topology MeasureTheory intervalIntegral Set

/-! ### ℂ-specialized interval-integral constant rules (the RCLike-generic Mathlib versions do
not match ℂ's default instance path under `rw`; cf. Zeta23.integral_const_mul_C) -/

theorem intervalIntegral_mul_const_C (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) :
    ∫ x in a..b, f x * c = (∫ x in a..b, f x) * c :=
  intervalIntegral.integral_mul_const c f

/-! ### Elementary bounds for points in the right half-plane -/

/-- for `x ≥ 0` real and `0 < re w`: `‖x + w‖ ≥ |im w|`. -/
theorem abs_im_le_norm_add {w : ℂ} (x : ℝ) : |w.im| ≤ ‖(x : ℂ) + w‖ := by
  simpa using Complex.abs_im_le_norm ((x : ℂ) + w)

theorem re_add_pos {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : 0 < ((x : ℂ) + w).re := by
  simp; linarith

theorem add_mem_slitPlane {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    (x : ℂ) + w ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.mpr (Or.inl (re_add_pos hw hx))

theorem add_ne_zero {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) : (x : ℂ) + w ≠ 0 :=
  fun h => by have := re_add_pos hw hx; rw [h] at this; simp at this

/-! ### The antiderivative `F(x) = log(x + w)` on `[0, ∞)` -/

theorem hasDerivAt_log_add {w : ℂ} (hw : 0 < w.re) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun y : ℝ => Complex.log ((y : ℂ) + w)) (((x : ℂ) + w)⁻¹) x :=
  (show HasDerivAt (fun z : ℂ => Complex.log (z + w)) (((x : ℂ) + w)⁻¹) (x : ℂ) by
    simpa [Function.comp_def] using (Complex.hasDerivAt_log (add_mem_slitPlane hw hx)).comp (x : ℂ)
      ((hasDerivAt_id (x : ℂ)).add_const w)).comp_ofReal

/-- FTC: `∫_m^{m+1} dx/(x+w) = log(m+1+w) − log(m+w)` for `m ≥ 0`. -/
theorem integral_inv_add_eq_log_sub {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = Complex.log (((m + 1 : ℝ) : ℂ) + w) - Complex.log ((m : ℂ) + w) :=
  integral_eq_sub_of_hasDerivAt (f := fun y : ℝ => Complex.log ((y : ℂ) + w))
    (fun x hx => hasDerivAt_log_add hw (by rw [uIcc_of_le (by linarith)] at hx; linarith [hx.1]))
    ((ContinuousOn.inv₀ (by fun_prop) fun x hx =>
      add_ne_zero hw (by rw [uIcc_of_le (by linarith)] at hx; linarith [hx.1])).intervalIntegrable)

/-! ### The per-interval expansion -/

/-- exact algebra: `1/(x+w) = 1/(m+w) − (x−m)/(m+w)² + (x−m)²/((m+w)²(x+w))`. -/
theorem inv_add_expand {w : ℂ} {x m : ℝ} (hxw : (x : ℂ) + w ≠ 0) (hmw : (m : ℂ) + w ≠ 0) :
    ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
        + ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w)) := by
  field_simp; push_cast; ring

/-- the per-interval remainder `ε_m(w) := ∫_m^{m+1} (x−m)²/((m+w)²(x+w)) dx`. -/
def eps (w : ℂ) (m : ℝ) : ℂ :=
  ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))

private lemma eps_integrand_intervalIntegrable {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    IntervalIntegrable (fun x : ℝ =>
      ((x - m : ℝ) : ℂ) ^ 2 / (((m : ℂ) + w) ^ 2 * ((x : ℂ) + w))) volume m (m + 1) :=
  (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by
    rw [uIcc_of_le (by linarith)] at hx
    exact mul_ne_zero (pow_ne_zero _ (add_ne_zero hw hm)) (add_ne_zero hw (by linarith [hx.1]))).intervalIntegrable

/-- `∫_m^{m+1} dx/(x+w) = 1/(m+w) − 1/(2(m+w)²) + ε_m`. -/
theorem integral_inv_add_eq {w : ℂ} (hw : 0 < w.re) {m : ℝ} (hm : 0 ≤ m) :
    ∫ x in m..(m + 1), ((x : ℂ) + w)⁻¹
      = ((m : ℂ) + w)⁻¹ - (1 / 2 : ℂ) / ((m : ℂ) + w) ^ 2 + eps w m := by
  rw [integral_congr fun x hx => inv_add_expand
    (add_ne_zero hw (by rw [uIcc_of_le (by linarith)] at hx; linarith [hx.1])) (add_ne_zero hw hm)]
  have hI : ∀ {f : ℝ → ℂ}, Continuous f → IntervalIntegrable f volume m (m + 1) :=
    fun hf => hf.intervalIntegrable _ _
  have hmid : ∫ x in m..(m + 1), ((x - m : ℝ) : ℂ) / ((m : ℂ) + w) ^ 2
      = ((1 / 2 : ℝ) : ℂ) * (((m : ℂ) + w) ^ 2)⁻¹ := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral_mul_const_C, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ => u) m]
    simp only [sub_self, add_sub_cancel_left, integral_id]; norm_num
  rw [integral_add ((hI (by fun_prop)).sub (hI (by fun_prop))) (eps_integrand_intervalIntegrable hw hm),
    integral_sub (hI (by fun_prop)) (hI (by fun_prop)), intervalIntegral.integral_const, hmid,
    show m + 1 - m = (1 : ℝ) by ring, one_smul]
  unfold eps; push_cast; ring

/-- bound: `‖ε_m‖ ≤ 1/(3 ‖m+w‖² |im w|)`. -/
theorem norm_eps_le {w : ℂ} (hw : 0 < w.re) (ht : 1 / 2 ≤ |w.im|) {m : ℝ} (hm : 0 ≤ m) :
    ‖eps w m‖ ≤ 1 / (3 * ‖(m : ℂ) + w‖ ^ 2 * |w.im|) := by
  have hM : 0 < ‖(m : ℂ) + w‖ := norm_pos_iff.mpr (add_ne_zero hw hm)
  have ht0 : 0 < |w.im| := by linarith
  refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans <|
    (intervalIntegral.integral_mono_on (by linarith) (eps_integrand_intervalIntegrable hw hm).norm
      ((by fun_prop : Continuous fun x : ℝ => (x - m) ^ 2 / (‖(m : ℂ) + w‖ ^ 2 * |w.im|)).intervalIntegrable _ _)
      fun x _ => ?_).trans_eq ?_
  · rw [norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left (abs_im_le_norm_add x) (by positivity))
  · rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_right (fun u : ℝ => u ^ 2) m]
    simp only [sub_self, add_sub_cancel_left, integral_pow]; norm_num; field_simp

/-! ### The sequence `z_n := n + 1 + w` -/

section Seq
variable {w : ℂ}

theorem natp1_re_pos (hw : 0 < w.re) (n : ℕ) : 0 < ((n : ℂ) + 1 + w).re := by
  simp; positivity

theorem natp1_ne_zero (hw : 0 < w.re) (n : ℕ) : (n : ℂ) + 1 + w ≠ 0 := fun h => by
  have := natp1_re_pos hw n; rw [h] at this; simp at this

theorem natp1_le_norm (hw : 0 < w.re) (n : ℕ) : (n : ℝ) + 1 ≤ ‖(n : ℂ) + 1 + w‖ := by
  have h := Complex.re_le_norm ((n : ℂ) + 1 + w)
  simp at h; linarith

/-- (I1) `1/z_n = [log z_{n+1} − log z_n] + (1/2)/z_n² − ε_{n+1}`. -/
theorem inv_natp1_eq (hw : 0 < w.re) (n : ℕ) :
    ((n : ℂ) + 1 + w)⁻¹
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) / ((n : ℂ) + 1 + w) ^ 2 - eps w ((n : ℝ) + 1) := by
  have h1 := integral_inv_add_eq hw (m := (n : ℝ) + 1) (by positivity)
  rw [integral_inv_add_eq_log_sub hw (by positivity),
    show ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w by push_cast; ring,
    show ((((n : ℝ) + 1 + 1 : ℝ)) : ℂ) + w = ((n + 1 : ℕ) : ℂ) + 1 + w by push_cast; ring] at h1
  linear_combination (-1 : ℂ) * h1

/-- the second-order telescoping remainder `ρ_n := 1/(z_n² z_{n+1})`. -/
def rho (w : ℂ) (n : ℕ) : ℂ := 1 / (((n : ℂ) + 1 + w) ^ 2 * ((n : ℂ) + 2 + w))

section PosRe
variable (hw : 0 < w.re)
include hw

/-- (I2) `1/z_n² = (1/z_n − 1/z_{n+1}) + ρ_n`. -/
theorem inv_natp1_sq_eq (n : ℕ) :
    1 / ((n : ℂ) + 1 + w) ^ 2
      = (((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n := by
  have h1 := natp1_ne_zero hw n
  have h2 : (n : ℂ) + 2 + w ≠ 0 := by convert natp1_ne_zero hw (n + 1) using 1; push_cast; ring
  rw [show ((n + 1 : ℕ) : ℂ) + 1 + w = (n : ℂ) + 2 + w by push_cast; ring, rho]
  field_simp; ring

theorem norm_rho_le (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖rho w n‖ ≤ 1 / (‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  have h1 := natp1_ne_zero hw n
  have ht0 : 0 < |w.im| := by linarith
  rw [rho, norm_div, norm_one, norm_mul, norm_pow]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (mul_le_mul_of_nonneg_left (by simpa using Complex.abs_im_le_norm ((n : ℂ) + 2 + w)) (by positivity))

theorem norm_eps_natp1_le (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    ‖eps w ((n : ℝ) + 1)‖ ≤ 1 / (3 * ‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|) := by
  simpa [show ((((n : ℝ) + 1 : ℝ)) : ℂ) + w = (n : ℂ) + 1 + w by push_cast; ring] using
    norm_eps_le hw ht (m := (n : ℝ) + 1) (by positivity)

/-- (I3) the partial sums of the digamma series, rearranged. -/
theorem partial_sum_eq (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
      = (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
        - (Complex.log ((N : ℂ) + 1 + w) - Complex.log ((0 : ℕ) + 1 + w : ℂ))
        - (1 / 2 : ℂ) * (((0 : ℕ) + 1 + w : ℂ)⁻¹ - ((N : ℂ) + 1 + w)⁻¹
            + ∑ n ∈ Finset.range N, rho w n)
        + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := by
  rw [Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.range N, (1 : ℂ) / (w + n + 1)
      = (Complex.log (((n + 1 : ℕ) : ℂ) + 1 + w) - Complex.log ((n : ℂ) + 1 + w))
        + (1 / 2 : ℂ) * ((((n : ℂ) + 1 + w)⁻¹ - (((n + 1 : ℕ) : ℂ) + 1 + w)⁻¹) + rho w n)
        - eps w ((n : ℝ) + 1) := fun n _ => by
    rw [show (1 : ℂ) / (w + n + 1) = ((n : ℂ) + 1 + w)⁻¹ by rw [one_div]; ring_nf]
    linear_combination inv_natp1_eq hw n + (1 / 2 : ℂ) * inv_natp1_sq_eq hw n
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun n => Complex.log ((n : ℂ) + 1 + w)) N, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_range_sub' (fun n => ((n : ℂ) + 1 + w)⁻¹) N]
  push_cast; ring

/-! ### Bounds: `Σ_{n<N} 1/‖z_n‖² ≤ 2/|im w|` by a real telescoping -/

theorem norm_sq_natp1_ge (n : ℕ) :
    ((n : ℝ) + 1) ^ 2 + w.im ^ 2 ≤ ‖(n : ℂ) + 1 + w‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp; nlinarith

theorem inv_norm_sq_le_telescope (ht : 1 / 2 ≤ |w.im|) (n : ℕ) :
    1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 * (1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)) := by
  have ht0 : 0 < |w.im| := by linarith
  rw [show 1 / ((n : ℝ) + |w.im|) - 1 / ((n : ℝ) + 1 + |w.im|)
      = 1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|)) by field_simp; ring]
  calc 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 1 / (((n : ℝ) + 1) ^ 2 + w.im ^ 2) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (norm_sq_natp1_ge hw n)
    _ ≤ 2 * (1 / (((n : ℝ) + |w.im|) * ((n : ℝ) + 1 + |w.im|))) := by
        rw [← sq_abs w.im, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg ((n : ℝ) + 1 - |w.im|)]

theorem sum_inv_norm_sq_le (ht : 1 / 2 ≤ |w.im|) (N : ℕ) :
    ∑ n ∈ Finset.range N, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| := by
  have ht0 : 0 < |w.im| := by linarith
  refine (Finset.sum_le_sum fun n _ => inv_norm_sq_le_telescope hw ht n).trans ?_
  rw [← Finset.mul_sum, Finset.sum_congr rfl (fun (i : ℕ) _ => by
    rw [show ((i : ℝ) + 1 + |w.im|) = (((i + 1 : ℕ) : ℝ) + |w.im|) by push_cast; ring]),
    Finset.sum_range_sub' (fun n : ℕ => 1 / ((n : ℝ) + |w.im|)) N]
  have : 0 ≤ 1 / ((N : ℝ) + |w.im|) := by positivity
  push_cast; rw [zero_add, div_eq_mul_one_div 2]; linarith

/-! ### Summability of the remainders and tsum bounds -/

theorem summable_inv_norm_sq :
    Summable (fun n : ℕ => 1 / ‖(n : ℂ) + 1 + w‖ ^ 2) :=
  Summable.of_nonneg_of_le (fun _ => by positivity)
    (fun n => div_le_div_of_nonneg_left zero_le_one (by positivity)
      (pow_le_pow_left₀ (by positivity) (natp1_le_norm hw n) 2))
    (by exact_mod_cast (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))

theorem summable_rho (ht : 1 / 2 ≤ |w.im|) : Summable (rho w) :=
  Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / |w.im|)) fun n =>
    (norm_rho_le hw ht n).trans (le_of_eq (by field_simp))

theorem summable_eps (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => eps w ((n : ℝ) + 1)) :=
  Summable.of_norm_bounded ((summable_inv_norm_sq hw).mul_left (1 / (3 * |w.im|))) fun n =>
    (norm_eps_natp1_le hw ht n).trans (le_of_eq (by field_simp))

theorem summable_norm_rho (ht : 1 / 2 ≤ |w.im|) : Summable (fun n => ‖rho w n‖) :=
  (summable_rho hw ht).norm

theorem summable_norm_eps (ht : 1 / 2 ≤ |w.im|) :
    Summable (fun n : ℕ => ‖eps w ((n : ℝ) + 1)‖) :=
  (summable_eps hw ht).norm

theorem tsum_inv_norm_sq_le (ht : 1 / 2 ≤ |w.im|) :
    ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 ≤ 2 / |w.im| :=
  Real.tsum_le_of_sum_range_le (fun n => by positivity) (sum_inv_norm_sq_le hw ht)

private lemma norm_tsum_le_of_bound (ht : 1 / 2 ≤ |w.im|) {f : ℕ → ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hbound : ∀ n : ℕ, ‖f n‖ ≤ c / (‖(n : ℂ) + 1 + w‖ ^ 2 * |w.im|)) :
    ‖∑' n, f n‖ ≤ 2 * c / w.im ^ 2 := by
  have ht0 : 0 < |w.im| := by linarith
  have hbd : ∀ n, ‖f n‖ ≤ (c / |w.im|) * (1 / ‖(n : ℂ) + 1 + w‖ ^ 2) := fun n =>
    (hbound n).trans (le_of_eq (by field_simp))
  have hsn : Summable (fun n => ‖f n‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbd ((summable_inv_norm_sq hw).mul_left _)
  exact ((norm_tsum_le_tsum_norm hsn).trans <|
    (hsn.tsum_le_tsum hbd ((summable_inv_norm_sq hw).mul_left _)).trans_eq tsum_mul_left).trans <|
    (mul_le_mul_of_nonneg_left (tsum_inv_norm_sq_le hw ht) (by positivity)).trans_eq
      (by rw [← sq_abs]; field_simp)

theorem norm_tsum_rho_le (ht : 1 / 2 ≤ |w.im|) : ‖∑' n, rho w n‖ ≤ 2 / w.im ^ 2 :=
  (norm_tsum_le_of_bound hw ht zero_le_one (norm_rho_le hw ht)).trans_eq (by ring)

theorem norm_tsum_eps_le (ht : 1 / 2 ≤ |w.im|) :
    ‖∑' n : ℕ, eps w ((n : ℝ) + 1)‖ ≤ (2 / 3) / w.im ^ 2 :=
  (norm_tsum_le_of_bound hw ht (by norm_num : (0 : ℝ) ≤ 1 / 3) fun n =>
    (norm_eps_natp1_le hw ht n).trans (le_of_eq (by rw [div_div, mul_assoc]))).trans_eq (by ring)

/-! ### Limits -/

/-- `Σ_{n<N} 1/(n+1) − log(N+1+w) → γ`. -/
theorem tendsto_harmonic_sub_clog :
    Tendsto (fun N : ℕ => (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1))
      - Complex.log ((N : ℂ) + 1 + w)) atTop (𝓝 (Real.eulerMascheroniConstant : ℂ)) := by
  -- split:  [H_N − Real.log(N+1)] − log(1 + w/(N+1))
  have hdecomp : ∀ N : ℕ, (∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) - Complex.log ((N : ℂ) + 1 + w)
      = (((harmonic N : ℚ) : ℝ) - Real.log ((N : ℝ) + 1) : ℝ) - Complex.log (1 + w / ((N : ℂ) + 1)) := fun N => by
    have hq' : 1 + w / ((N : ℂ) + 1) = ((N : ℂ) + 1 + w) / ((N : ℂ) + 1) := by field_simp
    have hlog : Complex.log ((N : ℂ) + 1 + w) = Real.log ((N : ℝ) + 1) + Complex.log (1 + w / ((N : ℂ) + 1)) := by
      rw [← Complex.log_ofReal_mul (by positivity : (0 : ℝ) < (N : ℝ) + 1)
        (hq' ▸ div_ne_zero (natp1_ne_zero hw N) (Nat.cast_add_one_ne_zero N)), hq']
      congr 1; push_cast; field_simp
    rw [hlog, Zeta23.DigammaSeries.harmonic_cast_eq]; push_cast; ring
  simp_rw [hdecomp]
  have h2 : Tendsto (fun N : ℕ => Complex.log (1 + w / ((N : ℂ) + 1))) atTop (𝓝 0) := by
    have hq : Tendsto (fun N : ℕ => w / ((N : ℂ) + 1)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa [norm_div, Zeta23.DigammaSeries.norm_natCast_add_one, div_eq_mul_inv] using
        tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ‖w‖
    exact Complex.log_one ▸ (continuousAt_clog (Or.inl zero_lt_one)).tendsto.comp (by simpa using hq.const_add 1)
  simpa using ((Complex.continuous_ofReal.tendsto _).comp Real.tendsto_harmonic_sub_log_add_one).sub h2

theorem tendsto_inv_natp1 : Tendsto (fun N : ℕ => ((N : ℂ) + 1 + w)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat (fun _ => norm_nonneg _) fun N => by
      rw [norm_inv, inv_eq_one_div]; exact one_div_le_one_div_of_le (by positivity) (natp1_le_norm hw N)

/-! ### The exact identity and the Stirling bound -/

/-- **Exact**: `ψ(w) = log(1+w) − 1/w − 1/(2(1+w)) − ½Σρ + Σε` for `0 < re w`, `|im w| ≥ 1`. -/
theorem digamma_eq (ht : 1 / 2 ≤ |w.im|) :
    Complex.digamma w = Complex.log (1 + w) - 1 / w - (1 / 2 : ℂ) * (1 + w)⁻¹
      - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) := by
  have hmem : w ∈ Complex.integerComplement := by
    rintro ⟨k, hk⟩
    have := congrArg Complex.im hk; simp at this; rw [← this] at ht; simp at ht; linarith
  have hR : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1)))
      atTop (𝓝 ((Real.eulerMascheroniConstant : ℂ) + Complex.log (1 + w)
        - (1 / 2 : ℂ) * ((1 + w)⁻¹ - 0 + ∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1))) := by
    have e : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℂ) + 1) - 1 / (w + n + 1))
        = ((∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1)) - Complex.log ((N : ℂ) + 1 + w))
          + Complex.log (1 + w)
          - (1 / 2 : ℂ) * ((1 + w)⁻¹ - ((N : ℂ) + 1 + w)⁻¹ + ∑ n ∈ Finset.range N, rho w n)
          + ∑ n ∈ Finset.range N, eps w ((n : ℝ) + 1) := fun N => by
      rw [partial_sum_eq hw N]; push_cast; ring_nf
    simp_rw [e]
    exact (((tendsto_harmonic_sub_clog hw).add tendsto_const_nhds).sub
      (((tendsto_const_nhds.sub (tendsto_inv_natp1 hw)).add
        (summable_rho hw ht).hasSum.tendsto_sum_nat).const_mul _)).add
      (summable_eps hw ht).hasSum.tendsto_sum_nat
  have := tendsto_nhds_unique (Zeta23.DigammaSeries.hasSum_digamma_series hmem).tendsto_sum_nat hR
  rw [sub_zero] at this; linear_combination this

/-- `log(1+w) − log w = 1/w − 1/(2w²) + ε_0`. -/
theorem log_one_add_sub_log :
    Complex.log (1 + w) - Complex.log w = w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0 := by
  have h1 := integral_inv_add_eq hw (m := 0) le_rfl
  rw [integral_inv_add_eq_log_sub hw (m := 0) le_rfl] at h1
  simpa [add_comm] using h1

theorem norm_eps_zero_le (ht : 1 / 2 ≤ |w.im|) : ‖eps w 0‖ ≤ (1 / 3) / |w.im| ^ 3 := by
  have h := norm_eps_le hw ht (m := 0) le_rfl
  have ht0 : 0 < |w.im| := by linarith
  have hw' : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  simp only [Complex.ofReal_zero, zero_add] at h
  calc ‖eps w 0‖ ≤ 1 / (3 * ‖w‖ ^ 2 * |w.im|) := h
    _ ≤ 1 / (3 * |w.im| ^ 2 * |w.im|) :=
        div_le_div_of_nonneg_left zero_le_one (by positivity) (by gcongr)
    _ = (1 / 3) / |w.im| ^ 3 := by field_simp

/-- **Stirling for ψ on the right half-plane strip**:
`‖ψ(w) − log w + 1/(2w)‖ ≤ 3 / (im w)²` for `0 < re w`, `|im w| ≥ 1/2`. -/
theorem digamma_stirling (ht : 1 / 2 ≤ |w.im|) :
    ‖Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w‖ ≤ 3 / w.im ^ 2 := by
  have hw0 : w ≠ 0 := fun h => by rw [h] at hw; simp at hw
  have h1w : 1 + w ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
  have ht0 : 0 < |w.im| := by linarith
  have hwn : |w.im| ≤ ‖w‖ := Complex.abs_im_le_norm w
  rw [show Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w
      = -(1 / 2 : ℂ) / (w ^ 2 * (1 + w)) + eps w 0
        - (1 / 2 : ℂ) * (∑' n, rho w n) + ∑' n : ℕ, eps w ((n : ℝ) + 1) by
    rw [digamma_eq hw ht, show Complex.log (1 + w) = Complex.log w + (w⁻¹ - (1 / 2 : ℂ) / w ^ 2 + eps w 0) by
      rw [← log_one_add_sub_log hw]; ring]; field_simp; ring]
  have hsq : |w.im| ^ 2 = w.im ^ 2 := sq_abs _
  have b1 : ‖-(1 / 2 : ℂ) / (w ^ 2 * (1 + w))‖ ≤ (1 / 2) / w.im ^ 2 := by
    rw [norm_div, norm_neg, norm_mul, norm_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, ← hsq]
    have h1 : 1 ≤ ‖1 + w‖ := le_trans (by simp; linarith) (Complex.re_le_norm (1 + w))
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith [pow_le_pow_left₀ ht0.le hwn 2])
  have b2 : ‖eps w 0‖ ≤ (2 / 3) / w.im ^ 2 := by
    refine le_trans (norm_eps_zero_le hw ht) ?_
    rw [← hsq, div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 < |w.im| ^ 2 := by positivity
    nlinarith [show |w.im| ^ 3 = |w.im| ^ 2 * |w.im| by ring]
  have b3 : ‖(1 / 2 : ℂ) * ∑' n, rho w n‖ ≤ 1 / w.im ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left (norm_tsum_rho_le hw ht) (by norm_num)).trans_eq (by ring)
  refine (norm_add_le _ _).trans <| (add_le_add ((norm_sub_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_
  calc _ ≤ (1 / 2) / w.im ^ 2 + (2 / 3) / w.im ^ 2 + 1 / w.im ^ 2 + (2 / 3) / w.im ^ 2 := by
        linarith [norm_tsum_eps_le hw ht]
    _ = (17 / 6) / w.im ^ 2 := by ring
    _ ≤ 3 / w.im ^ 2 := div_le_div_of_nonneg_right (by norm_num) (by rw [← hsq]; positivity)

end PosRe

end Seq

/-! ### Real part on vertical lines, and the H-Γ field for μ -/

section RePart

/-- `|Re ψ(a+it) − ½ log(a²+t²)| ≤ 4/t²` for `0 < a ≤ 1`, `|t| ≥ 1/2`
(Re log w = log ‖w‖ = ½log(a²+t²); |Re 1/(2w)| = a/(2(a²+t²)) ≤ 1/(2t²)). -/
theorem re_digamma_stirling {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    |(Complex.digamma ((a : ℂ) + Complex.I * t)).re - (1 / 2) * Real.log (a ^ 2 + t ^ 2)|
      ≤ 4 / t ^ 2 := by
  set w : ℂ := (a : ℂ) + Complex.I * t with hwdef
  have hre : w.re = a := by simp [hwdef]
  have him : w.im = t := by simp [hwdef]
  have hmain := digamma_stirling (w := w) (by rw [hre]; exact ha0) (by rw [him]; exact ht)
  rw [him] at hmain
  have ht0 : 0 < |t| := by linarith
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  have hlogre : (Complex.log w).re = (1 / 2) * Real.log (a ^ 2 + t ^ 2) := by
    rw [Complex.log_re, Complex.norm_eq_sqrt_sq_add_sq, hre, him, Real.log_sqrt (by positivity)]; ring
  have hinvre : ((1 / 2 : ℂ) / w).re = a / (2 * (a ^ 2 + t ^ 2)) := by
    rw [show (1 / 2 : ℂ) / w = ((1 / 2 : ℝ) : ℂ) * w⁻¹ by push_cast; ring, Complex.re_ofReal_mul,
      Complex.inv_re, Complex.normSq_apply, hre, him]; field_simp
  rw [show (Complex.digamma w).re - (1 / 2) * Real.log (a ^ 2 + t ^ 2)
      = (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re - a / (2 * (a ^ 2 + t ^ 2)) by
    rw [Complex.add_re, Complex.sub_re, hlogre, hinvre]; ring]
  have h1 : |(Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re| ≤ 3 / t ^ 2 :=
    (Complex.abs_re_le_norm _).trans hmain
  have h2 : |a / (2 * (a ^ 2 + t ^ 2))| ≤ 1 / t ^ 2 := by
    rw [abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) ht2]; nlinarith
  linarith [abs_sub (Complex.digamma w - Complex.log w + (1 / 2 : ℂ) / w).re (a / (2 * (a ^ 2 + t ^ 2))),
    show (3 : ℝ) / t ^ 2 + 1 / t ^ 2 = 4 / t ^ 2 by ring]

/-- and with `log |t|` in place of `½log(a²+t²)`: error `≤ (4 + a²/2)/t² ≤ 5/t²`. -/
theorem re_digamma_stirling' {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) {t : ℝ} (ht : 1 / 2 ≤ |t|) :
    |(Complex.digamma ((a : ℂ) + Complex.I * t)).re - Real.log (abs t)| ≤ 5 / t ^ 2 := by
  have h := re_digamma_stirling ha0 ha1 ht
  have ht0 : 0 < |t| := by linarith
  have ht2 : 0 < t ^ 2 := by rw [← sq_abs]; positivity
  have hl : (1 / 2) * Real.log (a ^ 2 + t ^ 2) - Real.log (abs t)
      = (1 / 2) * Real.log (1 + a ^ 2 / t ^ 2) := by
    rw [show a ^ 2 + t ^ 2 = t ^ 2 * (1 + a ^ 2 / t ^ 2) by rw [mul_add, mul_one, mul_div_cancel₀ _ ht2.ne', add_comm],
      Real.log_mul ht2.ne' (by positivity)]
    nth_rw 1 [← sq_abs]; rw [Real.log_pow]; push_cast; ring
  have hb : |(1 / 2) * Real.log (a ^ 2 + t ^ 2) - Real.log (abs t)| ≤ 1 / t ^ 2 := by
    have hlog := Real.log_le_sub_one_of_pos (by positivity : (0:ℝ) < 1 + a ^ 2 / t ^ 2)
    have ha2 : a ^ 2 / t ^ 2 ≤ 1 / t ^ 2 := div_le_div_of_nonneg_right (by nlinarith) ht2.le
    rw [hl, abs_of_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith [div_nonneg (sq_nonneg a) ht2.le])))]
    linarith [div_nonneg (sq_nonneg a) ht2.le]
  linarith [abs_sub_le (Complex.digamma ((a : ℂ) + Complex.I * t)).re
    ((1 / 2) * Real.log (a ^ 2 + t ^ 2)) (Real.log (abs t)),
    show (4 : ℝ) / t ^ 2 + 1 / t ^ 2 = 5 / t ^ 2 by ring]

/-- **H-Γ [eq:mufacts], Stirling clause** in the exact shape of `Zeta23.GammaFacts.stirling`:
`|μ(τ) − (1/2π) log(|τ|/2π)| ≤ C/τ²` for `|τ| ≥ 1`, with `C = 20/(2π) ≤ 4`. -/
theorem mu_stirling : ∃ C : ℝ, ∀ τ : ℝ, 1 ≤ |τ| →
    |Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))| ≤ C / τ ^ 2 := by
  refine ⟨20 / (2 * Real.pi), fun τ hτ => ?_⟩
  have hπ := Real.pi_pos
  have h := re_digamma_stirling' (a := 1 / 4) (by norm_num) (by norm_num)
    (t := τ / 2) (by rw [abs_div, abs_two]; linarith)
  have hτ0 : 0 < |τ| := by linarith
  have hlogs : Real.log (|τ| / (2 * Real.pi)) = Real.log |τ / 2| - Real.log Real.pi := by
    rw [abs_div, abs_two, Real.log_div hτ0.ne' (by positivity), Real.log_div hτ0.ne' two_ne_zero,
      Real.log_mul two_ne_zero hπ.ne']; ring
  rw [show Zeta23.mu τ - (1 / (2 * Real.pi)) * Real.log (|τ| / (2 * Real.pi))
      = (1 / (2 * Real.pi)) * ((Complex.digamma ((((1:ℝ) / 4 : ℝ)) + Complex.I * ((τ / 2 : ℝ) : ℂ))).re
        - Real.log |τ / 2|) by rw [Zeta23.MuFields.mu_eq τ, hlogs]; ring,
    abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / (2 * Real.pi))]
  exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (by field_simp; ring)

end RePart

end StirlingVert
end Zeta23
