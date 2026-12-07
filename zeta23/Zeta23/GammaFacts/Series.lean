/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/GammaFacts/Series.lean — the digamma partial-fraction series.

Target:  digamma z = −γ − 1/z + ∑'_{n≥0} (1/(n+1) − 1/(z+n+1))   for z ∈ ℂ_ℤ,
the Mathlib-missing piece needed for the remaining H-Γ fields
([eq:mufacts]; see Zeta23/GammaFacts.lean).  Route (modelled on Mathlib's
Analysis/SpecialFunctions/Trigonometric/Cotangent.lean, which does the same for
sin → cot):
  1. Weierstrass factors  1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}, with
     ‖wTerm n z‖ ≤ 3(‖z‖/(n+1))² for n+1 ≥ ‖z‖  (M-test input);
  2. the finite identity  (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1+wTerm n z);
  3. N → ∞ (GammaSeq_tendsto_Gamma + tendsto_harmonic_sub_log):
       Γ(z)⁻¹ = z·e^{γz}·∏'_n (1 + wTerm n z)            [Weierstrass product]
  4. logDeriv via Complex.logDeriv_tprod_eq_tsum          [digamma series].
This file has steps 1–3; step 4 is `digamma_series` at the bottom.
-/
import Zeta23.GammaFacts
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.IntegerCompl
import Mathlib.Analysis.PSeries

noncomputable section

namespace Zeta23
namespace DigammaSeries

open Complex Filter Topology

/-- Offset Weierstrass factor: `1 + wTerm n z = (1 + z/(n+1))·e^{−z/(n+1)}`. -/
def wTerm (n : ℕ) (z : ℂ) : ℂ := (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) - 1

lemma one_add_wTerm (n : ℕ) (z : ℂ) :
    1 + wTerm n z = (1 + z / (n + 1)) * Complex.exp (-(z / (n + 1))) := by
  unfold wTerm; ring

lemma norm_natCast_add_one (n : ℕ) : ‖((n : ℂ) + 1)‖ = (n : ℝ) + 1 := by
  rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by positivity)]

/-- The quadratic tail bound for the Weierstrass factor. -/
lemma norm_wTerm_le {z : ℂ} {n : ℕ} (h : ‖z‖ ≤ (n : ℝ) + 1) :
    ‖wTerm n z‖ ≤ 3 * (‖z‖ / ((n : ℝ) + 1)) ^ 2 := by
  set w : ℂ := z / ((n : ℂ) + 1) with hwdef
  have hwnorm : ‖w‖ = ‖z‖ / ((n : ℝ) + 1) := by rw [hwdef, norm_div, norm_natCast_add_one]
  have hwn : ‖w‖ ≤ 1 := by rw [hwnorm, div_le_one (by positivity)]; exact h
  have hr : ‖Complex.exp (-w) - 1 + w‖ ≤ ‖w‖ ^ 2 := by
    simpa [norm_neg, sub_neg_eq_add] using norm_exp_sub_one_sub_id_le (by rwa [norm_neg] : ‖(-w : ℂ)‖ ≤ 1)
  have hident : wTerm n z = (Complex.exp (-w) - 1 + w) - w ^ 2 + w * (Complex.exp (-w) - 1 + w) := by
    unfold wTerm; ring
  rw [hident, ← hwnorm]
  have h1 : ‖(Complex.exp (-w) - 1 + w) - w ^ 2‖ ≤ 2 * ‖w‖ ^ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_pow]; linarith)
  nlinarith [norm_add_le ((Complex.exp (-w) - 1 + w) - w ^ 2) (w * (Complex.exp (-w) - 1 + w)),
    (norm_mul w (Complex.exp (-w) - 1 + w)).le.trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _)),
    norm_nonneg w, hwn, sq_nonneg ‖w‖]

private lemma summable_inv_nat_add_one_sq : Summable (fun n : ℕ => (((n : ℝ) + 1) ^ 2)⁻¹) := by
  simpa [add_comm, Real.rpow_two] using
    (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2))

lemma summable_wBound (R : ℝ) : Summable (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2) := by
  rw [show (fun n : ℕ => 3 * (R / ((n : ℝ) + 1)) ^ 2) = fun n : ℕ => (3 * R ^ 2) * (((n : ℝ) + 1) ^ 2)⁻¹ from
    funext fun n => by rw [div_pow, div_eq_mul_inv]; ring]
  exact summable_inv_nat_add_one_sq.mul_left _

lemma summable_norm_wTerm (z : ℂ) : Summable (fun n => ‖wTerm n z‖) := by
  refine (summable_wBound ‖z‖).of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖⌉₊] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact norm_wTerm_le (by linarith [Nat.le_ceil ‖z‖, (Nat.cast_le (α := ℝ)).mpr hn])

lemma multipliable_one_add_wTerm (z : ℂ) : Multipliable fun n => 1 + wTerm n z :=
  Complex.multipliable_one_add_of_summable ((summable_norm_wTerm z).of_norm)

/-! ### The finite identity and the Weierstrass product -/

lemma harmonic_cast_eq (N : ℕ) :
    ((harmonic N : ℚ) : ℝ) = ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
  rw [harmonic]; push_cast; exact Finset.sum_congr rfl fun _ _ => (one_div _).symm

/-- The finite identity: (GammaSeq z N)⁻¹ = z·e^{(H_N − log N)z}·∏_{n<N}(1 + wTerm n z). -/
lemma inv_gammaSeq_eq {z : ℂ} (_hz : z ∈ Complex.integerComplement) {N : ℕ} (hN : 1 ≤ N) :
    (Complex.GammaSeq z N)⁻¹
      = z * Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1))
            - Real.log N : ℝ) : ℂ) * z)
          * ∏ n ∈ Finset.range N, (1 + wTerm n z) := by
  have hprod : ∏ n ∈ Finset.range N, (1 + wTerm n z)
      = (∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1)))
          * Complex.exp (-(∑ m ∈ Finset.range N, z / ((m : ℂ) + 1))) := by
    rw [Finset.prod_congr rfl fun n _ => one_add_wTerm n z, Finset.prod_mul_distrib,
      ← Complex.exp_sum, Finset.sum_neg_distrib]
  have hfact_ne : ((N.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hNz : ((N : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcpow : (N : ℂ) ^ z = Complex.exp (((Real.log N : ℝ) : ℂ) * z) := by
    rw [Complex.cpow_def_of_ne_zero hNz, show (N : ℂ) = ((N : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_log (Nat.cast_nonneg N)]
  have hdenom : ∏ j ∈ Finset.range (N + 1), (z + (j : ℂ))
      = z * ∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1)) := by
    rw [Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm]; congr 1
    exact Finset.prod_congr rfl fun n _ => by push_cast; ring
  have hfrac : ∏ n ∈ Finset.range N, (1 + z / ((n : ℂ) + 1))
      = (∏ n ∈ Finset.range N, (z + ((n : ℂ) + 1))) / ((N.factorial : ℕ) : ℂ) := by
    rw [Finset.prod_congr rfl fun (n : ℕ) _ => show 1 + z / ((n : ℂ) + 1) = (z + ((n : ℂ) + 1)) / ((n : ℂ) + 1) by
        have := Nat.cast_add_one_ne_zero (R := ℂ) n; field_simp; ring,
      Finset.prod_div_distrib, ← Finset.prod_range_add_one_eq_factorial N]; push_cast; rfl
  have hsumcast : (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ)
      = ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by push_cast; rfl
  have hzsum : ∑ m ∈ Finset.range N, z / ((m : ℂ) + 1)
      = z * ∑ m ∈ Finset.range N, 1 / ((m : ℂ) + 1) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
  rw [Complex.GammaSeq, hprod, hfrac, hdenom, hcpow, hzsum, ← hsumcast,
    Complex.ofReal_sub, sub_mul, Complex.exp_sub]
  set E1 : ℂ := Complex.exp ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ) * z) with hE1
  have hE1ne : E1 ≠ 0 := Complex.exp_ne_zero _
  have hE2ne : Complex.exp (((Real.log N : ℝ) : ℂ) * z) ≠ 0 := Complex.exp_ne_zero _
  rw [show Complex.exp (-(z * (((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) : ℝ) : ℂ))) = E1⁻¹ by
    rw [hE1, ← Complex.exp_neg]; congr 1; ring]
  field_simp

/-- **The Weierstrass product for 1/Γ** on the integer complement:
Γ(z)⁻¹ = z·e^{γz}·∏'ₙ (1 + z/(n+1))e^{−z/(n+1)}. -/
theorem inv_gamma_eq_prod {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    (Complex.Gamma z)⁻¹
      = z * Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z)
          * ∏' n : ℕ, (1 + wTerm n z) := by
  have hL : Tendsto (fun N => (Complex.GammaSeq z N)⁻¹) atTop (𝓝 ((Complex.Gamma z)⁻¹)) :=
    (Complex.GammaSeq_tendsto_Gamma z).inv₀ (Complex.Gamma_ne_zero fun m h => hz ⟨-(m : ℤ), by push_cast; rw [h]⟩)
  have hexp : Tendsto (fun N : ℕ => Complex.exp
      ((((∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1)) - Real.log N : ℝ) : ℂ) * z))
      atTop (𝓝 (Complex.exp ((Real.eulerMascheroniConstant : ℂ) * z))) :=
    (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp
        (Real.tendsto_harmonic_sub_log.congr fun n => by rw [harmonic_cast_eq])).mul_const z)
  refine tendsto_nhds_unique (hL.congr' ?_)
    ((tendsto_const_nhds (x := z).mul hexp).mul (multipliable_one_add_wTerm z).hasProd.tendsto_prod_nat)
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN using inv_gammaSeq_eq hz hN

private lemma add_nat_add_one_ne_zero {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    z + ((n : ℂ) + 1) ≠ 0 := by
  have := Complex.integerComplement_add_ne_zero hz ((n : ℤ) + 1)
  push_cast at this ⊢; convert this using 2

private lemma one_add_div_nat_add_one_ne_zero {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    1 + z / ((n : ℂ) + 1) ≠ 0 := fun h => add_nat_add_one_ne_zero hz n <| by
  have h2 := congrArg (· * ((n : ℂ) + 1)) h
  simp only [add_mul, one_mul, zero_mul, div_mul_cancel₀ _ (Nat.cast_add_one_ne_zero (R := ℂ) n)] at h2
  linear_combination h2

/-- The logarithmic derivative of a single Weierstrass factor. -/
lemma logDeriv_one_add_wTerm {z : ℂ} (hz : z ∈ Complex.integerComplement) (n : ℕ) :
    logDeriv (fun s => 1 + wTerm n s) z = 1 / (z + n + 1) - 1 / ((n : ℂ) + 1) := by
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hzn' : z + (n : ℂ) + 1 ≠ 0 := by rw [add_assoc]; exact add_nat_add_one_ne_zero hz n
  rw [show (fun s => 1 + wTerm n s) = fun s : ℂ => (1 + s / ((n : ℂ) + 1)) * Complex.exp (-(s / ((n : ℂ) + 1))) from
    funext (one_add_wTerm n)]
  have hd1 : HasDerivAt (fun s : ℂ => 1 + s / ((n : ℂ) + 1)) (1 / ((n : ℂ) + 1)) z := by
    simpa [one_div] using ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).const_add 1
  have hd2 : HasDerivAt (fun s : ℂ => Complex.exp (-(s / ((n : ℂ) + 1))))
      (-(1 / ((n : ℂ) + 1)) * Complex.exp (-(z / ((n : ℂ) + 1)))) z := by
    simpa [mul_comm] using ((hasDerivAt_id z).div_const ((n : ℂ) + 1)).neg.cexp
  rw [logDeriv_apply, (hd1.fun_mul hd2).deriv]
  have hexpne : Complex.exp (-(z / ((n : ℂ) + 1))) ≠ 0 := Complex.exp_ne_zero _
  have h3 : (1 : ℂ) + (n : ℂ) + z ≠ 0 := fun h => hzn' (by linear_combination h)
  field_simp [h3]
  linear_combination (-z) * mul_inv_cancel₀ h3

/-- Summability of the digamma partial-fraction series. -/
theorem summable_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  refine Summable.of_norm (Summable.of_norm_bounded_eventually
    (g := fun n : ℕ => 2 * ‖z‖ * ((((n : ℝ) + 1) ^ 2)⁻¹)) (summable_inv_nat_add_one_sq.mul_left _) ?_)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [Filter.eventually_ge_atTop ⌈2 * ‖z‖⌉₊] with n hn
  have hn1 : ((n : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
  have hzn' : z + (n : ℂ) + 1 ≠ 0 := by rw [add_assoc]; exact add_nat_add_one_ne_zero hz n
  have hident : 1 / ((n : ℂ) + 1) - 1 / (z + n + 1) = z / (((n : ℂ) + 1) * (z + n + 1)) := by field_simp; ring
  have hlow : ((n : ℝ) + 1) / 2 ≤ ‖z + (n : ℂ) + 1‖ := by
    have h2 := norm_sub_le (z + (n : ℂ) + 1) z
    rw [show (z + (n : ℂ) + 1) - z = ((n : ℂ) + 1) by ring, norm_natCast_add_one] at h2
    linarith [norm_nonneg z, (Nat.le_ceil (2 * ‖z‖)).trans (Nat.cast_le.mpr hn)]
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hident, norm_div, norm_mul, norm_natCast_add_one]
  exact (div_le_div_of_nonneg_left (norm_nonneg z) (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * (((n : ℝ) + 1) / 2))
    (mul_le_mul_of_nonneg_left hlow (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1))).trans_eq (by field_simp)

/-- **The digamma partial-fraction series, HasSum form**:
Σₙ (1/(n+1) − 1/(z+n+1)) converges to ψ(z) + γ + 1/z on the integer complement. -/
theorem hasSum_digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / (z + n + 1))
      (Complex.digamma z + (Real.eulerMascheroniConstant : ℂ) + 1 / z) := by
  set γc : ℂ := ((Real.eulerMascheroniConstant : ℝ) : ℂ) with hγc
  have hz0 : z ≠ 0 := Complex.integerComplement.ne_zero hz
  have hzero : ∀ m : ℕ, z ≠ -(m : ℂ) := fun m h => hz ⟨-(m : ℤ), by push_cast; rw [h]⟩
  have hΓne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero hzero
  have hopenZ : IsOpen Complex.integerComplement := isOpen_compl_range_intCast
  set U : Set ℂ := Metric.ball (0 : ℂ) (‖z‖ + 1) with hU
  have hzU : z ∈ U := by rw [hU, Metric.mem_ball, dist_zero_right]; linarith [norm_nonneg z]
  have htend : MultipliableLocallyUniformlyOn (fun n (s : ℂ) => 1 + wTerm n s) U := by
    refine Summable.multipliableLocallyUniformlyOn_nat_one_add Metric.isOpen_ball
      (summable_wBound (‖z‖ + 1)) ?_ (fun n => (by unfold wTerm; fun_prop : Continuous (wTerm n)).continuousOn)
    filter_upwards [Filter.eventually_ge_atTop ⌈‖z‖ + 1⌉₊] with n hn x hx
    have hx1 : ‖x‖ ≤ ‖z‖ + 1 := by rw [hU, Metric.mem_ball, dist_zero_right] at hx; linarith
    exact (norm_wTerm_le (hx1.trans ((Nat.le_ceil _).trans (le_trans (Nat.cast_le.mpr hn) (by linarith))))).trans (by gcongr)
  have hfne : ∀ n : ℕ, (fun s : ℂ => 1 + wTerm n s) z ≠ 0 := fun n => by
    dsimp only; rw [one_add_wTerm]; exact mul_ne_zero (one_add_div_nat_add_one_ne_zero hz n) (Complex.exp_ne_zero _)
  have hgne : z * Complex.exp (γc * z) ≠ 0 := mul_ne_zero hz0 (Complex.exp_ne_zero _)
  have hPne : (∏' n : ℕ, (1 + wTerm n z)) ≠ 0 := fun h =>
    inv_ne_zero hΓne (by have h2 := inv_gamma_eq_prod hz; rwa [h, mul_zero] at h2)
  have hcongr : (fun n : ℕ => logDeriv (fun s => 1 + wTerm n s) z)
      = fun n : ℕ => -(1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) :=
    funext fun n => by rw [logDeriv_one_add_wTerm hz n]; ring
  have hlogP : logDeriv (fun s => ∏' n : ℕ, (1 + wTerm n s)) z
      = ∑' n : ℕ, logDeriv (fun s => 1 + wTerm n s) z :=
    logDeriv_tprod_eq_tsum Metric.isOpen_ball hzU hfne
      (fun n => (by unfold wTerm; fun_prop : Differentiable ℂ fun s : ℂ => 1 + wTerm n s).differentiableOn)
      (hcongr ▸ (summable_digamma_series hz).neg) htend hPne
  have hgdiff : Differentiable ℂ fun s : ℂ => s * Complex.exp (γc * s) := by fun_prop
  have hPdiff : DifferentiableAt ℂ (fun s => ∏' n : ℕ, (1 + wTerm n s)) z :=
    ((Complex.differentiable_one_div_Gamma z).div (hgdiff z) hgne).congr_of_eventuallyEq <| by
      filter_upwards [hopenZ.mem_nhds hz] with s hs
      rw [Pi.div_apply, inv_gamma_eq_prod hs, ← hγc,
        mul_div_cancel_left₀ _ (mul_ne_zero (Complex.integerComplement.ne_zero hs) (Complex.exp_ne_zero _))]
  have hldinv : logDeriv (fun s => (Complex.Gamma s)⁻¹) z = -Complex.digamma z := by
    rw [show (fun s => (Complex.Gamma s)⁻¹) = (·⁻¹) ∘ Complex.Gamma from rfl,
      logDeriv_comp (differentiableAt_inv hΓne) (Complex.differentiableAt_Gamma z hzero),
      logDeriv_inv, Complex.digamma_def, logDeriv_apply]; field_simp
  have hev2 : (fun s => (Complex.Gamma s)⁻¹)
      =ᶠ[nhds z] fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s) := by
    filter_upwards [hopenZ.mem_nhds hz] with s hs using inv_gamma_eq_prod hs
  have hldg : logDeriv (fun s : ℂ => s * Complex.exp (γc * s)) z = 1 / z + γc := by
    have h1 : HasDerivAt (fun s : ℂ => Complex.exp (γc * s)) (γc * Complex.exp (γc * z)) z := by
      simpa [mul_comm] using (by simpa using (hasDerivAt_id z).const_mul γc : HasDerivAt (fun s : ℂ => γc * s) γc z).cexp
    have he : Complex.exp (γc * z) ≠ 0 := Complex.exp_ne_zero _
    rw [logDeriv_apply, ((hasDerivAt_id' z).fun_mul h1).deriv]; field_simp
  have hmain : -Complex.digamma z = (1 / z + γc) - ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
    rw [← hldinv, show logDeriv (fun s => (Complex.Gamma s)⁻¹) z
        = logDeriv (fun s => (s * Complex.exp (γc * s)) * ∏' n : ℕ, (1 + wTerm n s)) z by
      simp only [logDeriv_apply, hev2.deriv_eq, hev2.eq_of_nhds],
      logDeriv_mul z hgne hPne (hgdiff z) hPdiff, hldg, hlogP, hcongr, tsum_neg, sub_eq_add_neg]
  rw [← show ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) = Complex.digamma z + γc + 1 / z by
    linear_combination hmain]
  exact (summable_digamma_series hz).hasSum

/-- **The digamma partial-fraction series** (paper [eq:mufacts]'s parenthetical, the
keystone for the remaining H-Γ fields):
ψ(z) = −γ − 1/z + Σ'ₙ (1/(n+1) − 1/(z+n+1)) for z off the integers. -/
theorem digamma_series {z : ℂ} (hz : z ∈ Complex.integerComplement) :
    Complex.digamma z = -(Real.eulerMascheroniConstant : ℂ) - 1 / z
      + ∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1)) := by
  rw [(hasSum_digamma_series hz).tsum_eq]; ring

end DigammaSeries
end Zeta23
