/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ExplicitFormula/Expansion.lean — the logarithmic derivative of ξ′ on the line Re s = 5/4.
 [XF′ §2]:
 * E := ξ′/ξ = L − A  (Lfn + ζ′/ζ;  A = −ζ′/ζ = LSeries Λ,  B := −A′ = LSeries (Λ·log));
 * Lemma 2.1:  ξ″/ξ′ = E + E′/E,  E′ = L′ + B;
 * FREEZING in closed form: replacing L by a constant Λ⋆ and L′ by 0 in E′/E = (L′+B)/(L−A) gives
   B/(Λ⋆ − A) ( = Σ_j Λ⋆^{−(j+1)} B A^j = Σ_N C_J(N;Λ⋆) N^{−s}, see LSeries_xiCoeffJ ),
   with the EXACT identity  (L′+B)/(L−A) − B/(Λ⋆−A) = L′/(L−A) + B(Λ⋆−L)/((L−A)(Λ⋆−A))
   and hence  ‖·‖ ≤ ‖L′‖/(‖L‖−A₀) + B₀‖L−Λ⋆‖/((‖L‖−A₀)(‖Λ⋆‖−A₀))  (no series on this side);
 * line estimates at σ = 5/4:  ‖A‖ ≤ A₀, ‖B‖ ≤ B₀,  Re L(5/4+it) ≥ ½log|t| − C,
   ‖L′(5/4+it)‖ ≤ C/|t|,  ‖L(5/4+it) − L⋆(τ)‖ ≤ C(|t−τ|+1)/min(t,τ)  (Stirling: GammaFacts).
-/
import Zeta23.XiPrime.ExplicitFormula
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.Dirichlet

open scoped BigOperators ArithmeticFunction ComplexConjugate
open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace Zeta23
namespace XiPrime

/-! ## 1. E, A, B -/

/-- E := ξ′/ξ = L + ζ′/ζ (meaningful on Re s > 1, where ζ ≠ 0). -/
def Efn (s : ℂ) : ℂ := Lfn s + logDeriv riemannZeta s

/-- A := Σ Λ(n) n^{−s} = −ζ′/ζ. -/
def Afn (s : ℂ) : ℂ := LSeries (fun n => ((Λ n : ℝ) : ℂ)) s

/-- B := Σ Λ(n) log n · n^{−s} = −A′. -/
def Bfn (s : ℂ) : ℂ := LSeries (fun n => ((Λ n * Real.log n : ℝ) : ℂ)) s

/-- the open half-plane Re s > 1. -/
theorem isOpen_one_lt_re : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const Complex.continuous_re

/-- abscissa of absolute convergence of Λ is ≤ 1. -/
theorem abscissa_vonMangoldt_le_one :
    LSeries.abscissaOfAbsConv (fun n => ((Λ n : ℝ) : ℂ)) ≤ 1 :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun _ hy =>
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by simpa using hy)

/-- the B-coefficients are logMul of the A-coefficients. -/
theorem logMul_vonMangoldt :
    LSeries.logMul (fun n => ((Λ n : ℝ) : ℂ)) = fun n => ((Λ n * Real.log n : ℝ) : ℂ) := by
  funext n; simp only [LSeries.logMul]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [Complex.ofReal_mul, Complex.ofReal_log (Nat.cast_nonneg n), Complex.ofReal_natCast]; ring

section OneLtRe
variable {s : ℂ} (hs : 1 < s.re)
include hs

theorem one_lt_re_of : s ≠ 1 ∧ s ≠ 0 ∧ 0 < s.re ∧ riemannZeta s ≠ 0 :=
  ⟨fun h => by rw [h] at hs; simp at hs, fun h => by rw [h] at hs; simp at hs; linarith,
    by linarith, riemannZeta_ne_zero_of_one_lt_re hs⟩

theorem logDeriv_zeta_eq_neg_Afn : logDeriv riemannZeta s = -Afn s := by
  have h2 := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
  unfold Afn; rw [logDeriv, Pi.div_apply, h2]; ring

theorem hasDerivAt_Afn : HasDerivAt Afn (-Bfn s) s := by
  have := LSeries_hasDerivAt (lt_of_le_of_lt abscissa_vonMangoldt_le_one (by exact_mod_cast hs))
  rwa [logMul_vonMangoldt] at this

/-- B is absolutely summable on Re s > 1. -/
theorem summable_Bfn : LSeriesSummable (fun n => ((Λ n * Real.log n : ℝ) : ℂ)) s := by
  have := LSeriesSummable_logMul_of_lt_re (lt_of_le_of_lt abscissa_vonMangoldt_le_one (by exact_mod_cast hs))
  rwa [logMul_vonMangoldt] at this

/-- L is differentiable on Re s > 0 away from 0 and 1 (here: Re s > 1). -/
theorem differentiableAt_Lfn : DifferentiableAt ℂ Lfn s := by
  obtain ⟨hs1, hs0, hpos, -⟩ := one_lt_re_of hs
  unfold Lfn
  have hA := Zeta23.WeilEF.analyticAt_Gammaℝ hpos
  have hG : DifferentiableAt ℂ (logDeriv Complex.Gammaℝ) s := by
    have : logDeriv Complex.Gammaℝ = fun z => deriv Gammaℝ z / Gammaℝ z := funext fun z => logDeriv_apply _ z
    rw [this]; exact hA.deriv.differentiableAt.div hA.differentiableAt (Gammaℝ_ne_zero_of_re_pos hpos)
  exact (hG.add ((differentiableAt_const _).div differentiableAt_id hs0)).add
    ((differentiableAt_const _).div (differentiableAt_id.sub_const 1) (sub_ne_zero.mpr hs1))

/-- logDeriv ζ is differentiable on Re s > 1 with derivative B (= −A′). -/
theorem hasDerivAt_logDeriv_zeta : HasDerivAt (logDeriv riemannZeta) (Bfn s) s := by
  have h := (hasDerivAt_Afn hs).neg
  rw [neg_neg] at h
  exact h.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_one_lt_re.mem_nhds hs) fun _ => logDeriv_zeta_eq_neg_Afn)

theorem differentiableAt_Efn : DifferentiableAt ℂ Efn s :=
  (differentiableAt_Lfn hs).add (hasDerivAt_logDeriv_zeta hs).differentiableAt

/-- ξ′ = ξ · E on Re s > 1 (Seam.xiDeriv_eq_xi_mul). -/
theorem xiDeriv_eq_xi_mul_Efn : xiDeriv s = xi s * Efn s :=
  let ⟨hs1, _, hpos, hζ⟩ := one_lt_re_of hs; xiDeriv_eq_xi_mul hpos hs1 hζ

theorem xi_ne_zero_of_one_lt_re : xi s ≠ 0 :=
  let ⟨hs1, _, hpos, hζ⟩ := one_lt_re_of hs; xi_ne_zero_of_re_pos hpos hs1 hζ

/-- E(s) ≠ 0 wherever ξ′(s) ≠ 0 (Re s > 1). -/
theorem Efn_ne_zero (hne : xiDeriv s ≠ 0) : Efn s ≠ 0 := fun h =>
  hne (by rw [xiDeriv_eq_xi_mul_Efn hs, h, mul_zero])

/-- **[XF′ Lemma 2.1]**  ξ″/ξ′ = E + E′/E on Re s > 1 wherever ξ′ ≠ 0. -/
theorem logDeriv_xiDeriv_eq_Efn (hne : xiDeriv s ≠ 0) :
    logDeriv xiDeriv s = Efn s + deriv Efn s / Efn s := by
  obtain ⟨hs1, -, hpos, hζ⟩ := one_lt_re_of hs
  have hev : xiDeriv =ᶠ[𝓝 s] fun z => xi z * Efn z :=
    Filter.eventually_of_mem (isOpen_one_lt_re.mem_nhds hs) fun _ => xiDeriv_eq_xi_mul_Efn
  rw [show logDeriv xiDeriv s = logDeriv (fun z => xi z * Efn z) s by
      simp only [logDeriv_apply, hev.deriv_eq, hev.self_of_nhds],
    logDeriv_mul (f := xi) (g := Efn) s (xi_ne_zero_of_one_lt_re hs) (Efn_ne_zero hs hne)
      (xi_differentiable s) (differentiableAt_Efn hs), logDeriv_xi_eq hpos hs1 hζ, logDeriv_apply]
  rfl

end OneLtRe

/-! ## 2. Freezing, in closed form (pure algebra) -/

/-- the exact freezing identity. -/
theorem freeze_identity {L L' A B Λs : ℂ} (hLA : L - A ≠ 0) (hΛA : Λs - A ≠ 0) :
    (L' + B) / (L - A) - B / (Λs - A) = L' / (L - A) + B * (Λs - L) / ((L - A) * (Λs - A)) := by
  field_simp
  ring

theorem norm_sub_ge_of_le {L A : ℂ} {A₀ : ℝ} (hA : ‖A‖ ≤ A₀) : ‖L‖ - A₀ ≤ ‖L - A‖ := by
  linarith [norm_sub_norm_le L A]

/-- **the freezing bound**: for ‖A‖ ≤ A₀ < min(‖L‖, ‖Λ⋆‖) and ‖B‖ ≤ B₀,
‖(L′+B)/(L−A) − B/(Λ⋆−A)‖ ≤ ‖L′‖/(‖L‖−A₀) + B₀‖L−Λ⋆‖/((‖L‖−A₀)(‖Λ⋆‖−A₀)). -/
theorem freeze_bound {L L' A B Λs : ℂ} {A₀ B₀ : ℝ} (hA : ‖A‖ ≤ A₀) (hB : ‖B‖ ≤ B₀)
    (hL : A₀ < ‖L‖) (hΛ : A₀ < ‖Λs‖) :
    ‖(L' + B) / (L - A) - B / (Λs - A)‖
      ≤ ‖L'‖ / (‖L‖ - A₀) + B₀ * ‖L - Λs‖ / ((‖L‖ - A₀) * (‖Λs‖ - A₀)) := by
  have h1 : ‖L‖ - A₀ ≤ ‖L - A‖ := norm_sub_ge_of_le hA
  have h2 : ‖Λs‖ - A₀ ≤ ‖Λs - A‖ := norm_sub_ge_of_le hA
  have hp1 : 0 < ‖L‖ - A₀ := sub_pos.mpr hL
  have hp2 : 0 < ‖Λs‖ - A₀ := sub_pos.mpr hΛ
  have hB0 : 0 ≤ B₀ := (norm_nonneg _).trans hB
  rw [freeze_identity (norm_pos_iff.mp (hp1.trans_le h1)) (norm_pos_iff.mp (hp2.trans_le h2))]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div]; exact div_le_div_of_nonneg_left (norm_nonneg _) hp1 h1
  · rw [norm_div, norm_mul, norm_mul, norm_sub_rev Λs L]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
      (by positivity) (mul_le_mul h1 h2 hp2.le (norm_nonneg _))

/-! ## 3. Uniform bounds for A and B on the line Re s = 5/4 -/

/-- Uniform bound on an absolutely convergent L-series in the half-plane `Re s ≥ c`. -/
theorem LSeries_norm_le_of_re_ge {a : ℕ → ℂ} {c : ℝ} (hsum : LSeriesSummable a (c : ℂ)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, c ≤ s.re → ‖LSeries a s‖ ≤ M := by
  have hnorm : Summable (fun n : ℕ => ‖LSeries.term a (c : ℂ) n‖) := summable_norm_iff.mpr hsum
  refine ⟨∑' n : ℕ, ‖LSeries.term a (c : ℂ) n‖, tsum_nonneg fun _ => norm_nonneg _, fun s hs => ?_⟩
  have hle : ∀ n : ℕ, ‖LSeries.term a s n‖ ≤ ‖LSeries.term a (c : ℂ) n‖ := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [LSeries.term_zero]
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    simp only [hn.ne', if_false, Complex.ofReal_re]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hs)
  have hsum' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hnorm
  exact (norm_tsum_le_tsum_norm hsum').trans (hsum'.tsum_le_tsum hle hnorm)

theorem norm_Afn_le_at {c : ℝ} (hc : 1 < c) :
    ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ t : ℝ, ‖Afn ((c : ℂ) + t * I)‖ ≤ A₀ := by
  obtain ⟨M, hM0, hM⟩ := LSeries_norm_le_of_re_ge
    (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc))
  exact ⟨M, hM0, fun t => hM _ (by simp)⟩

theorem norm_Bfn_le_at {c : ℝ} (hc : 1 < c) :
    ∃ B₀ : ℝ, 0 ≤ B₀ ∧ ∀ t : ℝ, ‖Bfn ((c : ℂ) + t * I)‖ ≤ B₀ := by
  obtain ⟨M, hM0, hM⟩ := LSeries_norm_le_of_re_ge (summable_Bfn (s := (c : ℂ)) (by simpa using hc))
  exact ⟨M, hM0, fun t => hM _ (by simp)⟩

theorem re_54 (t : ℝ) : (((5/4 : ℝ) : ℂ) + t * I).re = 5/4 := by simp
theorem one_lt_re_54 (t : ℝ) : 1 < (((5/4 : ℝ) : ℂ) + t * I).re := by rw [re_54]; norm_num

theorem norm_Afn_le : ∃ A₀ : ℝ, 0 ≤ A₀ ∧ ∀ t : ℝ, ‖Afn (((5/4 : ℝ) : ℂ) + t * I)‖ ≤ A₀ :=
  norm_Afn_le_at (by norm_num)

/-! ## 4. L on the line Re s = 5/4 (Stirling via Zeta23.GammaFacts) -/

section line
open Real in
/-- the complex logarithm near the positive imaginary axis:
‖log(5/8 + i t/2) − (log(t/2) + iπ/2)‖ ≤ 4/t for t ≥ 2. -/
theorem norm_log_w_sub_le {t : ℝ} (ht : 2 ≤ t) :
    ‖Complex.log (((5/8:ℝ):ℂ) + ((t/2:ℝ):ℂ) * I)
        - (((Real.log (t/2) : ℝ) : ℂ) + ((Real.pi/2 : ℝ) : ℂ) * I)‖ ≤ 4 / t := by
  set w : ℂ := ((5/8:ℝ):ℂ) + ((t/2:ℝ):ℂ) * I with hw
  have hwre : w.re = 5/8 := by simp [hw]
  have hwim : w.im = t/2 := by simp [hw]
  have ht0 : 0 < t := by linarith
  have ht2 : 0 < t/2 := by linarith
  have hnorm_sq : ‖w‖ ^ 2 = (5/8)^2 + (t/2)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hwre, hwim]; ring
  have hnorm_ge : t/2 ≤ ‖w‖ := by simpa [hwim, abs_of_pos ht2] using Complex.abs_im_le_norm w
  have hnorm_pos : 0 < ‖w‖ := ht2.trans_le hnorm_ge
  have hnorm_le : ‖w‖ ≤ 5/8 + t/2 := by
    simpa [hwre, hwim, abs_of_pos ht2, abs_of_pos (by norm_num : (0:ℝ) < 5/8)] using
      Complex.norm_le_abs_re_add_abs_im w
  have hre_bd : |Real.log ‖w‖ - Real.log (t/2)| ≤ 5 / (4 * t) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log ht2 hnorm_ge)), ← Real.log_div hnorm_pos.ne' ht2.ne']
    have h3 := div_le_div_of_nonneg_right hnorm_le ht2.le
    rw [show (5/8 + t/2) / (t/2) = 5 / (4 * t) + 1 by field_simp; ring] at h3
    linarith [Real.log_le_sub_one_of_pos (show 0 < ‖w‖ / (t/2) by positivity)]
  have him_bd : |Complex.arg w - Real.pi/2| ≤ 5 / (2 * t) := by
    set u : ℝ := w.im / ‖w‖ with hu
    set v : ℝ := Real.pi/2 - Real.arcsin u with hv
    have hv0 : 0 ≤ v := sub_nonneg.mpr (Real.arcsin_le_pi_div_two u)
    have hv1 : v ≤ Real.pi/2 := by linarith [Real.arcsin_nonneg.mpr (show 0 ≤ u by rw [hu, hwim]; positivity)]
    have hsinv : Real.sin v = (5/8) / ‖w‖ := by
      rw [hv, ← Real.arccos_eq_pi_div_two_sub_arcsin, Real.sin_arccos,
        show 1 - u ^ 2 = ((5/8) / ‖w‖) ^ 2 by rw [hu, hwim, div_pow, div_pow]; field_simp; nlinarith [hnorm_sq],
        Real.sqrt_sq (by positivity)]
    have hj := Real.mul_le_sin hv0 hv1; rw [hsinv] at hj
    rw [Complex.arg_of_re_nonneg (by rw [hwre]; norm_num),
      show Real.arcsin u - Real.pi / 2 = -v by rw [hv]; ring, abs_neg, abs_of_nonneg hv0]
    calc v = Real.pi / 2 * (2 / Real.pi * v) := by field_simp
      _ ≤ Real.pi / 2 * ((5/8) / ‖w‖) := mul_le_mul_of_nonneg_left hj (by positivity)
      _ ≤ 4 / 2 * ((5/8) / (t/2)) :=
          mul_le_mul (by linarith [Real.pi_le_four]) (div_le_div_of_nonneg_left (by norm_num) ht2 hnorm_ge)
            (by positivity) (by norm_num)
      _ = 5 / (2 * t) := by field_simp; ring
  calc ‖Complex.log w - (((Real.log (t/2) : ℝ) : ℂ) + ((Real.pi/2 : ℝ) : ℂ) * I)‖
      ≤ |(Complex.log w - (((Real.log (t/2) : ℝ) : ℂ) + ((Real.pi/2 : ℝ) : ℂ) * I)).re|
        + |(Complex.log w - (((Real.log (t/2) : ℝ) : ℂ) + ((Real.pi/2 : ℝ) : ℂ) * I)).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 5 / (4 * t) + 5 / (2 * t) := by simpa [Complex.log_re, Complex.log_im] using add_le_add hre_bd him_bd
    _ ≤ 4 / t := by rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) ht0]; nlinarith

theorem half_s54 (t : ℝ) : (((5/4:ℝ):ℂ) + t * I) / 2 = ((5/8:ℝ):ℂ) + ((t/2:ℝ):ℂ) * I := by
  push_cast; ring

theorem norm_s54_ge (t : ℝ) : |t| ≤ ‖((5/4:ℝ):ℂ) + t * I‖ := by
  simpa using Complex.abs_im_le_norm (((5/4:ℝ):ℂ) + t * I)

theorem norm_s54_sub_one_ge (t : ℝ) : |t| ≤ ‖((5/4:ℝ):ℂ) + t * I - 1‖ := by
  simpa using Complex.abs_im_le_norm (((5/4:ℝ):ℂ) + t * I - 1)

theorem norm_inv_le_of_le {z : ℂ} {a : ℝ} (ha : 0 < a) (h : a ≤ ‖z‖) : ‖z⁻¹‖ ≤ a⁻¹ := by
  rw [norm_inv]; exact inv_anti₀ ha h

/-- **one-point Stirling for L**: ‖L(5/4+it) − L⋆(t)‖ ≤ 8/t for t ≥ 2,
L⋆(t) = ½log(t/2π) + iπ/4 (Defs.Lstar). -/
theorem norm_Lfn_sub_Lstar_self_le {t : ℝ} (ht : 2 ≤ t) :
    ‖Lfn (((5/4:ℝ):ℂ) + t * I) - Lstar t‖ ≤ 8 / t := by
  have ht0 : 0 < t := by linarith
  set s : ℂ := ((5/4:ℝ):ℂ) + t * I with hs
  set w : ℂ := ((5/8:ℝ):ℂ) + ((t/2:ℝ):ℂ) * I with hw
  have hwim' : w.im = t/2 := by simp [hw]
  have hstir' : ‖Complex.digamma w - Complex.log w + (1/2 : ℂ) / w‖ ≤ 6 / t :=
    (Zeta23.StirlingVert.digamma_stirling (by simp [hw])
      (by rw [hwim', abs_of_pos (by linarith)]; linarith)).trans
      (by rw [hwim', div_le_div_iff₀ (by positivity) ht0]; nlinarith)
  have hs_inv : ‖s⁻¹‖ ≤ t⁻¹ := norm_inv_le_of_le ht0 (by rw [hs]; simpa [abs_of_pos ht0] using norm_s54_ge t)
  have hs1_inv : ‖(s - 1)⁻¹‖ ≤ t⁻¹ := norm_inv_le_of_le ht0 (by rw [hs]; simpa [abs_of_pos ht0] using norm_s54_sub_one_ge t)
  have hw_inv : ‖w⁻¹‖ ≤ (t/2)⁻¹ := norm_inv_le_of_le (by positivity)
    (by simpa [hwim', abs_of_pos (by positivity : 0 < t/2)] using Complex.abs_im_le_norm w)
  rw [show Lfn s - Lstar t
      = (1/2 : ℂ) * (Complex.digamma w - Complex.log w + (1/2 : ℂ) / w)
        + (1/2 : ℂ) * (Complex.log w - (((Real.log (t/2) : ℝ) : ℂ) + ((Real.pi/2 : ℝ) : ℂ) * I))
        + (-(1/4 : ℂ) * w⁻¹ + s⁻¹ + (s - 1)⁻¹) by
    rw [Lfn_eq_digamma (by rw [hs, re_54]; norm_num), show s / 2 = w from half_s54 t, Lstar,
      show t / (2 * Real.pi) = (t/2) / Real.pi by ring, Real.log_div (by positivity) Real.pi_pos.ne']
    simp only [one_div]; push_cast; ring]
  have hI3 : ‖-(1/4 : ℂ) * w⁻¹ + s⁻¹ + (s - 1)⁻¹‖ ≤ (1/4) * (t/2)⁻¹ + t⁻¹ + t⁻¹ :=
    norm_add₃_le.trans (by
      have : ‖-(1/4 : ℂ) * w⁻¹‖ ≤ (1/4) * (t/2)⁻¹ := by
        rw [norm_mul, norm_neg, show ‖(1/4 : ℂ)‖ = 1/4 by norm_num]; gcongr
      linarith)
  calc _ ≤ ‖(1/2 : ℂ) * (Complex.digamma w - Complex.log w + (1/2 : ℂ) / w)‖
        + ‖(1/2 : ℂ) * (Complex.log w - (((Real.log (t/2) : ℝ) : ℂ) + ((Real.pi/2 : ℝ) : ℂ) * I))‖
        + ‖-(1/4 : ℂ) * w⁻¹ + s⁻¹ + (s - 1)⁻¹‖ := norm_add₃_le
    _ ≤ (1/2) * (6 / t) + (1/2) * (4 / t) + ((1/4) * (t/2)⁻¹ + t⁻¹ + t⁻¹) := by
        refine add_le_add (add_le_add ?_ ?_) hI3
        · rw [norm_mul, show ‖(1/2:ℂ)‖ = 1/2 by norm_num]; gcongr
        · rw [norm_mul, show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
          exact mul_le_mul_of_nonneg_left (norm_log_w_sub_le ht) (by norm_num)
    _ = (15/2) / t := by field_simp; ring
    _ ≤ 8 / t := by rw [div_le_div_iff₀ ht0 ht0]; nlinarith

/-- ordered case of |log t − log τ| ≤ |t − τ| / min t τ. -/
theorem log_sub_log_le_of_le {t τ : ℝ} (hτ : 0 < τ) (h : τ ≤ t) :
    Real.log t - Real.log τ ≤ (t - τ) / τ := by
  rw [← Real.log_div (hτ.trans_le h).ne' hτ.ne', show (t - τ) / τ = t / τ - 1 by field_simp]
  exact Real.log_le_sub_one_of_pos (div_pos (hτ.trans_le h) hτ)

theorem abs_log_sub_log_le {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) :
    |Real.log t - Real.log τ| ≤ |t - τ| / min t τ := by
  rcases le_total τ t with h | h
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hτ h)), abs_of_nonneg (sub_nonneg.mpr h)]
    exact log_sub_log_le_of_le hτ h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log ht h)),
      abs_of_nonpos (sub_nonpos.mpr h), neg_sub, neg_sub]
    exact log_sub_log_le_of_le ht h

/-- ‖L⋆(t) − L⋆(τ)‖ = ½|log t − log τ| ≤ |t−τ|/(2 min t τ). -/
theorem norm_Lstar_sub_Lstar_le {t τ : ℝ} (ht : 0 < t) (hτ : 0 < τ) :
    ‖Lstar t - Lstar τ‖ ≤ |t - τ| / (2 * min t τ) := by
  have e : Lstar t - Lstar τ = (((Real.log t - Real.log τ) / 2 : ℝ) : ℂ) := by
    unfold Lstar
    rw [Real.log_div ht.ne' (by positivity), Real.log_div hτ.ne' (by positivity)]
    push_cast; ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two, div_le_div_iff₀ two_pos (by positivity)]
  have := (le_div_iff₀ (lt_min ht hτ)).mp (abs_log_sub_log_le ht hτ)
  linarith

/-- **L against a frozen L⋆(τ)**: ‖L(5/4+it) − L⋆(τ)‖ ≤ (|t−τ| + 16)/(2 min t τ) for t, τ ≥ 2. -/
theorem norm_Lfn_sub_Lstar_le {t τ : ℝ} (ht : 2 ≤ t) (hτ : 2 ≤ τ) :
    ‖Lfn (((5/4:ℝ):ℂ) + t * I) - Lstar τ‖ ≤ (|t - τ| + 16) / (2 * min t τ) := by
  have ht0 : 0 < t := by linarith
  have hm : 0 < min t τ := lt_min ht0 (by linarith)
  have h8 : 8 / t ≤ 16 / (2 * min t τ) := by
    rw [div_le_div_iff₀ ht0 (by positivity)]; nlinarith [min_le_left t τ]
  calc ‖Lfn (((5/4:ℝ):ℂ) + t * I) - Lstar τ‖
      ≤ ‖Lfn (((5/4:ℝ):ℂ) + t * I) - Lstar t‖ + ‖Lstar t - Lstar τ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 8 / t + |t - τ| / (2 * min t τ) := add_le_add (norm_Lfn_sub_Lstar_self_le ht) (norm_Lstar_sub_Lstar_le ht0 (by linarith))
    _ ≤ (|t - τ| + 16) / (2 * min t τ) := by linarith [show (|t - τ| + 16) / (2 * min t τ) = 16 / (2 * min t τ) + |t - τ| / (2 * min t τ) by ring]

/-- ‖L⋆(τ)‖ ≥ ½ log(τ/2π). -/
theorem norm_Lstar_ge (τ : ℝ) : Real.log (τ / (2 * Real.pi)) / 2 ≤ ‖Lstar τ‖ :=
  (le_abs_self _).trans (by simpa [Lstar] using Complex.abs_re_le_norm (Lstar τ))

/-- ‖L(5/4+it)‖ ≥ ½ log(t/2π) − 8/t for t ≥ 2. -/
theorem norm_Lfn_ge {t : ℝ} (ht : 2 ≤ t) :
    Real.log (t / (2 * Real.pi)) / 2 - 8 / t ≤ ‖Lfn (((5/4:ℝ):ℂ) + t * I)‖ := by
  have h3 := norm_sub_norm_le (Lstar t) (Lfn (((5/4:ℝ):ℂ) + t * I))
  rw [norm_sub_rev] at h3
  linarith [norm_Lfn_sub_Lstar_self_le ht, norm_Lstar_ge t]

end line

/-! ## 5. L′ on the line, conjugation symmetry, and the uniform bound for E′/E -/

section deriv_conj

theorem norm_sub₃_le' {a b c : ℂ} : ‖a - b - c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ :=
  (norm_sub_le (a - b) c).trans (add_le_add (norm_sub_le a b) le_rfl)

/-- the digamma form of L (the right side of Seam.Lfn_eq_digamma), for differentiation. -/
def LfnD (s : ℂ) : ℂ :=
  -(Real.log Real.pi : ℂ) / 2 + (1 / 2 : ℂ) * Complex.digamma (s / 2) + 1 / s + 1 / (s - 1)

theorem isOpen_re_pos : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re

theorem Lfn_eventuallyEq_LfnD {s : ℂ} (hs : 0 < s.re) : Lfn =ᶠ[𝓝 s] LfnD :=
  Filter.eventually_of_mem (isOpen_re_pos.mem_nhds hs) fun _ => Lfn_eq_digamma

theorem mem_integerComplement_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    z ∈ Complex.integerComplement := fun ⟨_, hn⟩ => by simp [← hn] at hz

theorem hasDerivAt_LfnD {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsi : (s / 2).im ≠ 0) :
    HasDerivAt LfnD
      ((1 / 4 : ℂ) * deriv Complex.digamma (s / 2) - (s ^ 2)⁻¹ - ((s - 1) ^ 2)⁻¹) s := by
  have hψ : HasDerivAt (fun z => Complex.digamma (z / 2)) (deriv Complex.digamma (s / 2) * (1 / 2)) s :=
    (Zeta23.Stirling.differentiableAt_digamma (mem_integerComplement_of_im_ne_zero hsi)).hasDerivAt.comp s
      (by simpa using (hasDerivAt_id s).div_const (2:ℂ))
  have hinv : HasDerivAt (fun z : ℂ => 1 / z) (-(s ^ 2)⁻¹) s := by simpa [one_div] using hasDerivAt_inv hs0
  have hinv1 : HasDerivAt (fun z : ℂ => 1 / (z - 1)) (-((s - 1) ^ 2)⁻¹) s := by
    simpa [one_div, Function.comp_def] using (hasDerivAt_inv (sub_ne_zero.mpr hs1)).comp s ((hasDerivAt_id s).sub_const 1)
  exact ((((hasDerivAt_const s (-(Real.log Real.pi : ℂ) / 2)).add (hψ.const_mul (1/2 : ℂ))).add hinv).add hinv1).congr_deriv (by ring)

theorem deriv_Lfn_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) (hsi : s.im ≠ 0) :
    deriv Lfn s = (1 / 4 : ℂ) * deriv Complex.digamma (s / 2) - (s ^ 2)⁻¹ - ((s - 1) ^ 2)⁻¹ := by
  rw [(Lfn_eventuallyEq_LfnD hs).deriv_eq]
  exact (hasDerivAt_LfnD (fun h => by simp [h] at hs) hs1
    (by rw [Complex.div_ofNat_im]; exact div_ne_zero hsi two_ne_zero)).deriv

/-- ‖ψ′(w)‖ ≤ 1/Im(w)² + 2/|Im w| for Re w > 0, |Im w| ≥ 1/2 (trigamma series + Zeta23.StirlingVert). -/
theorem norm_deriv_digamma_le {w : ℂ} (hw : 0 < w.re) (hwi : 1 / 2 ≤ |w.im|) :
    ‖deriv Complex.digamma w‖ ≤ 1 / w.im ^ 2 + 2 / |w.im| := by
  have hwi0 : w.im ≠ 0 := fun h => by rw [h, abs_zero] at hwi; norm_num at hwi
  have hshift : ∀ n : ℕ, ‖1 / (w + ((n + 1 : ℕ) : ℂ)) ^ 2‖ = 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := fun n => by
    rw [norm_div, norm_one, norm_pow]; congr 2; push_cast; ring_nf
  have hsn : Summable (fun n : ℕ => ‖1 / (w + (n : ℂ)) ^ 2‖) :=
    (summable_nat_add_iff 1).mp ((Zeta23.StirlingVert.summable_inv_norm_sq hw).congr fun n => (hshift n).symm)
  rw [← (Zeta23.Stirling.hasSum_trigamma (mem_integerComplement_of_im_ne_zero hwi0)).tsum_eq]
  calc ‖∑' n : ℕ, 1 / (w + (n : ℂ)) ^ 2‖ ≤ ∑' n : ℕ, ‖1 / (w + (n : ℂ)) ^ 2‖ := norm_tsum_le_tsum_norm hsn
    _ = 1 / ‖w‖ ^ 2 + ∑' n : ℕ, 1 / ‖(n : ℂ) + 1 + w‖ ^ 2 := by
        rw [hsn.tsum_eq_zero_add, tsum_congr hshift]; simp [norm_pow]
    _ ≤ 1 / w.im ^ 2 + 2 / |w.im| := by
        refine add_le_add (div_le_div_of_nonneg_left zero_le_one (by positivity) ?_)
          (Zeta23.StirlingVert.tsum_inv_norm_sq_le hw hwi)
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm w) 2

/-- **L′ on the line**: ‖L′(5/4+it)‖ ≤ 3/|t| for |t| ≥ 2. -/
theorem norm_deriv_Lfn_le {t : ℝ} (ht : 2 ≤ |t|) :
    ‖deriv Lfn (((5/4:ℝ):ℂ) + t * I)‖ ≤ 3 / |t| := by
  set s : ℂ := ((5/4:ℝ):ℂ) + t * I with hs
  have ht0 : 0 < |t| := by linarith
  have hsre : s.re = 5/4 := re_54 t
  have hsim : s.im = t := by simp [hs]
  have hs1 : s ≠ 1 := fun h => by rw [h] at hsim; simp at hsim; exact (abs_pos.mp ht0) hsim.symm
  rw [deriv_Lfn_eq (by rw [hsre]; norm_num) hs1 (by rw [hsim]; exact abs_pos.mp ht0)]
  have hwim : (s/2).im = t/2 := by rw [Complex.div_ofNat_im, hsim]
  have hψ := norm_deriv_digamma_le (w := s / 2) (by rw [Complex.div_ofNat_re, hsre]; norm_num)
    (by rw [hwim, abs_div, abs_two]; linarith)
  rw [hwim, abs_div, abs_two] at hψ
  have hs_inv : ‖(s ^ 2)⁻¹‖ ≤ (|t| ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg t) (norm_s54_ge t) 2)
  have hs1_inv : ‖((s - 1) ^ 2)⁻¹‖ ≤ (|t| ^ 2)⁻¹ := by
    rw [norm_inv, norm_pow]; exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg t) (norm_s54_sub_one_ge t) 2)
  calc ‖(1 / 4 : ℂ) * deriv Complex.digamma (s / 2) - (s ^ 2)⁻¹ - ((s - 1) ^ 2)⁻¹‖
      ≤ ‖(1 / 4 : ℂ) * deriv Complex.digamma (s / 2)‖ + ‖(s ^ 2)⁻¹‖ + ‖((s - 1) ^ 2)⁻¹‖ := norm_sub₃_le'
    _ ≤ (1/4) * (1 / (t/2) ^ 2 + 2 / (|t| / 2)) + (|t| ^ 2)⁻¹ + (|t| ^ 2)⁻¹ := by
        refine add_le_add (add_le_add ?_ hs_inv) hs1_inv
        rw [norm_mul, show ‖(1/4:ℂ)‖ = 1/4 by norm_num]; gcongr
    _ = 3 / |t| ^ 2 + 1 / |t| := by
        rw [show (t / 2) ^ 2 = |t| ^ 2 / 4 by rw [div_pow, sq_abs]; norm_num]; field_simp; ring
    _ ≤ 3 / |t| := by rw [div_add_div _ _ (by positivity) ht0.ne', div_le_div_iff₀ (by positivity) ht0]; nlinarith

end deriv_conj

/-! ## 6. Conjugation symmetry on the line -/

section symmetry

theorem logDeriv_xi_conj (s : ℂ) : logDeriv xi (conj s) = conj (logDeriv xi s) := by
  rw [logDeriv_apply, logDeriv_apply, show deriv xi = xiDeriv from rfl, xiDeriv_conj, xi_conj,
    map_div₀]

theorem Efn_eq_logDeriv_xi {s : ℂ} (hs : 1 < s.re) : Efn s = logDeriv xi s :=
  let ⟨hs1, _, hpos, hζ⟩ := one_lt_re_of hs; (logDeriv_xi_eq hpos hs1 hζ).symm

theorem conj_re_gt {s : ℂ} (hs : 1 < s.re) : 1 < (conj s).re := by rwa [Complex.conj_re]

theorem Efn_conj {s : ℂ} (hs : 1 < s.re) : Efn (conj s) = conj (Efn s) := by
  rw [Efn_eq_logDeriv_xi hs, Efn_eq_logDeriv_xi (conj_re_gt hs), logDeriv_xi_conj]

/-- E′/E = ξ″/ξ′ − E (Lemma 2.1 rearranged). -/
theorem derivE_div_E_eq {s : ℂ} (hs : 1 < s.re) (hne : xiDeriv s ≠ 0) :
    deriv Efn s / Efn s = logDeriv xiDeriv s - Efn s := by
  rw [logDeriv_xiDeriv_eq_Efn hs hne]; ring

theorem xiDeriv_conj_ne_zero {s : ℂ} (hne : xiDeriv s ≠ 0) : xiDeriv (conj s) ≠ 0 := by
  rw [xiDeriv_conj]; exact (map_ne_zero _).mpr hne

theorem derivE_div_E_conj {s : ℂ} (hs : 1 < s.re) (hne : xiDeriv s ≠ 0) :
    deriv Efn (conj s) / Efn (conj s) = conj (deriv Efn s / Efn s) := by
  rw [derivE_div_E_eq (conj_re_gt hs) (xiDeriv_conj_ne_zero hne), derivE_div_E_eq hs hne,
    logDeriv_xiDeriv_conj, Efn_conj hs, map_sub]

/-- an L-series with REAL coefficients is conjugation-equivariant. -/
theorem LSeries_real_conj (a : ℕ → ℝ) (s : ℂ) :
    LSeries (fun n => ((a n : ℝ) : ℂ)) (conj s) = conj (LSeries (fun n => ((a n : ℝ) : ℂ)) s) := by
  rw [LSeries, LSeries, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, map_div₀, Complex.conj_ofReal]
    congr 1
    simpa only [Complex.conj_natCast] using Complex.cpow_conj (n : ℂ) s
      (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)

theorem Afn_conj (s : ℂ) : Afn (conj s) = conj (Afn s) := LSeries_real_conj _ s
theorem Bfn_conj (s : ℂ) : Bfn (conj s) = conj (Bfn s) := LSeries_real_conj _ s

theorem conj_s54 (t : ℝ) : conj (((5/4:ℝ):ℂ) + t * I) = ((5/4:ℝ):ℂ) + (-t:ℝ) * I := by
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

end symmetry

/-! ## G. The generic line layer: archimedean line data (c, Λ, Λ⋆)  [XF′ §2 / §9.1 in one statement]

Everything the explicit formulas need on a line Re s = c about E := Λ + ζ′/ζ (ξ′: Λ = L, E = ξ′/ξ; W: Λ = L₂,
E = E₂ = W/ζ) follows from five Stirling-type facts about Λ and the frozen-parameter map Λ⋆ = Lpar, packaged as
ArchLineData, plus the single per-object input  hE : ∀ t, E(c+it) ≠ 0.  Instances: §7 below (Λ = Lfn, Lpar = Lstar,
c = 5/4) and Hardy/EFExpansion.lean (Λ = L2, Lpar = L2star, 9/8 ≤ c ≤ 5/4). -/

section generic

theorem log_two_pi_le_two : Real.log (2 * Real.pi) ≤ 2 := by
  have h1 : 2 * Real.pi ≤ Real.exp 2 := by
    have := Real.pi_lt_d2; have := Real.exp_one_gt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  exact (Real.log_le_log (by positivity) h1).trans_eq (Real.log_exp 2)

theorem log_four_le_two : Real.log 4 ≤ 2 :=
  (Real.log_le_log (by norm_num) (by linarith [Real.pi_gt_three])).trans log_two_pi_le_two

/-- E_Λ := Λ + ζ′/ζ. (Efn = EofL Lfn and E2fn = EofL L2, by rfl.) -/
def EofL (Λf : ℂ → ℂ) (s : ℂ) : ℂ := Λf s + logDeriv riemannZeta s

/-- **archimedean line data** for (c, Λ, Λ⋆). -/
structure ArchLineData (c : ℝ) (Λf : ℂ → ℂ) (Lpar : ℝ → ℂ) : Prop where
  one_lt : 1 < c
  le : c ≤ 3 / 2
  analytic : ∀ t : ℝ, AnalyticAt ℂ Λf ((c:ℂ) + t * I)
  conj_symm : ∀ z : ℂ, 1 < z.re → z.im ≠ 0 → Λf (conj z) = conj (Λf z)
  two_pt : ∃ C : ℝ, ∀ t τ : ℝ, 2 ≤ t → 2 ≤ τ → ‖Λf ((c:ℂ) + t * I) - Lpar τ‖ ≤ C * (|t - τ| + 1) / min t τ
  deriv_le : ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t → ‖deriv Λf ((c:ℂ) + t * I)‖ ≤ C / t
  lower : ∃ C : ℝ, ∀ t : ℝ, 2 ≤ t → Real.log t / 2 - C ≤ ‖Λf ((c:ℂ) + t * I)‖
  lower_par : ∃ C : ℝ, ∀ τ : ℝ, 2 ≤ τ → Real.log τ / 2 - C ≤ ‖Lpar τ‖

variable {c : ℝ} {Λf : ℂ → ℂ} {Lpar : ℝ → ℂ}

theorem re_lineC (c t : ℝ) : ((c:ℂ) + t * I).re = c := by simp
theorem im_lineC (c t : ℝ) : ((c:ℂ) + t * I).im = t := by simp
theorem continuous_lineC (c : ℝ) : Continuous (fun t : ℝ => (c:ℂ) + t * I) := by fun_prop
theorem conj_lineC' (c t : ℝ) : conj ((c:ℂ) + t * I) = (c:ℂ) + (-t:ℝ) * I := by
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring

theorem EofL_eq_sub {s : ℂ} (hs : 1 < s.re) : EofL Λf s = Λf s - Afn s := by
  rw [EofL, logDeriv_zeta_eq_neg_Afn hs]; ring

/-- ζ′/ζ is analytic on Re s > 1. -/
theorem analyticAt_logDeriv_zeta {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ (logDeriv riemannZeta) s :=
  DifferentiableOn.analyticAt (fun _ hz => (hasDerivAt_logDeriv_zeta hz).differentiableAt.differentiableWithinAt)
    (isOpen_one_lt_re.mem_nhds hs)

theorem ArchLineData.analyticAt_E (h : ArchLineData c Λf Lpar) (t : ℝ) :
    AnalyticAt ℂ (EofL Λf) ((c:ℂ) + t * I) :=
  (h.analytic t).add (analyticAt_logDeriv_zeta (by rw [re_lineC]; exact h.one_lt))

theorem ArchLineData.deriv_E (h : ArchLineData c Λf Lpar) (t : ℝ) :
    deriv (EofL Λf) ((c:ℂ) + t * I) = deriv Λf ((c:ℂ) + t * I) + Bfn ((c:ℂ) + t * I) :=
  ((h.analytic t).differentiableAt.hasDerivAt.add
    (hasDerivAt_logDeriv_zeta (by rw [re_lineC]; exact h.one_lt))).deriv

theorem ArchLineData.derivE_div_E_eq (h : ArchLineData c Λf Lpar) (t : ℝ) :
    deriv (EofL Λf) ((c:ℂ) + t * I) / EofL Λf ((c:ℂ) + t * I)
      = (deriv Λf ((c:ℂ) + t * I) + Bfn ((c:ℂ) + t * I)) / (Λf ((c:ℂ) + t * I) - Afn ((c:ℂ) + t * I)) := by
  rw [h.deriv_E, EofL_eq_sub (by rw [re_lineC]; exact h.one_lt)]

/-- continuity along the line of E, E′, and of E′/E where E ≠ 0. -/
theorem ArchLineData.continuous_E_line (h : ArchLineData c Λf Lpar) :
    Continuous (fun t : ℝ => EofL Λf ((c:ℂ) + t * I)) :=
  continuous_iff_continuousAt.mpr fun t =>
    ((h.analyticAt_E t).continuousAt).comp_of_eq (continuous_lineC c).continuousAt rfl

theorem ArchLineData.continuous_derivE_line (h : ArchLineData c Λf Lpar) :
    Continuous (fun t : ℝ => deriv (EofL Λf) ((c:ℂ) + t * I)) :=
  continuous_iff_continuousAt.mpr fun t =>
    ((h.analyticAt_E t).deriv.continuousAt).comp_of_eq (continuous_lineC c).continuousAt rfl

theorem ArchLineData.continuous_derivE_div_E_line (h : ArchLineData c Λf Lpar)
    (hE : ∀ t : ℝ, EofL Λf ((c:ℂ) + t * I) ≠ 0) :
    Continuous (fun t : ℝ => deriv (EofL Λf) ((c:ℂ) + t * I) / EofL Λf ((c:ℂ) + t * I)) :=
  h.continuous_derivE_line.div h.continuous_E_line hE

/-- conjugation symmetry of E off the real axis on Re s > 1. -/
theorem ArchLineData.E_conj (h : ArchLineData c Λf Lpar) {z : ℂ} (hz : 1 < z.re) (hzi : z.im ≠ 0) :
    EofL Λf (conj z) = conj (EofL Λf z) := by
  rw [EofL, EofL, h.conj_symm z hz hzi, logDeriv_zeta_eq_neg_Afn hz, logDeriv_zeta_eq_neg_Afn (conj_re_gt hz),
    Afn_conj, map_add, map_neg]

/-- the derivative inherits the conjugation symmetry (E analytic on the open set {Re > 1, Im ≠ 0}). -/
theorem ArchLineData.derivE_conj (h : ArchLineData c Λf Lpar) {t : ℝ} (ht : t ≠ 0) :
    deriv (EofL Λf) (conj ((c:ℂ) + t * I)) = conj (deriv (EofL Λf) ((c:ℂ) + t * I)) := by
  set s : ℂ := (c:ℂ) + t * I with hs
  have h1 : HasDerivAt (fun z => conj (EofL Λf (conj z))) (conj (deriv (EofL Λf) s)) (conj s) :=
    (h.analyticAt_E t).differentiableAt.hasDerivAt.conj_conj
  have hopen : IsOpen {z : ℂ | 1 < z.re ∧ z.im ≠ 0} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_ne_fun Complex.continuous_im continuous_const)
  have hev : (fun z => conj (EofL Λf (conj z))) =ᶠ[𝓝 (conj s)] EofL Λf :=
    Filter.eventually_of_mem (hopen.mem_nhds ⟨by simp [hs, h.one_lt], by simp [hs, ht]⟩)
      fun _ hz => by dsimp only; rw [h.E_conj hz.1 hz.2, Complex.conj_conj]
  exact (h1.congr_of_eventuallyEq hev.symm).deriv

theorem ArchLineData.derivE_div_E_conj (h : ArchLineData c Λf Lpar) {t : ℝ} (ht : t ≠ 0) :
    deriv (EofL Λf) ((c:ℂ) + (-t:ℝ) * I) / EofL Λf ((c:ℂ) + (-t:ℝ) * I)
      = conj (deriv (EofL Λf) ((c:ℂ) + t * I) / EofL Λf ((c:ℂ) + t * I)) := by
  rw [← conj_lineC', h.derivE_conj ht, h.E_conj (by rw [re_lineC]; exact h.one_lt) (by rw [im_lineC]; exact ht),
    map_div₀]

/-- **the uniform bound for E′/E on the line**, given E ≠ 0 there. -/
theorem ArchLineData.derivE_div_E_uniform (h : ArchLineData c Λf Lpar)
    (hE : ∀ t : ℝ, EofL Λf ((c:ℂ) + t * I) ≠ 0) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ t : ℝ, ‖deriv (EofL Λf) ((c:ℂ) + t * I) / EofL Λf ((c:ℂ) + t * I)‖ ≤ CE := by
  obtain ⟨A₀, hA0, hA⟩ := norm_Afn_le_at h.one_lt
  obtain ⟨B₀, hB0, hB⟩ := norm_Bfn_le_at h.one_lt
  obtain ⟨C₁, hlow⟩ := h.lower
  obtain ⟨C₂, hder⟩ := h.deriv_le
  set t₀ : ℝ := max 2 (Real.exp (2 * (A₀ + |C₁| + 1)))
  have hlarge : ∀ t : ℝ, t₀ ≤ t →
      ‖deriv (EofL Λf) ((c:ℂ) + t * I) / EofL Λf ((c:ℂ) + t * I)‖ ≤ |C₂| / 2 + B₀ := fun t ht => by
    have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
    have hlog : 2 * (A₀ + |C₁| + 1) ≤ Real.log t := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans ht)
    have hL : A₀ + 1 ≤ ‖Λf ((c:ℂ) + t * I)‖ := by linarith [hlow t ht2, le_abs_self C₁]
    rw [h.derivE_div_E_eq, norm_div]
    have hden : 1 ≤ ‖Λf ((c:ℂ) + ↑t * I) - Afn ((c:ℂ) + ↑t * I)‖ := by
      linarith [norm_sub_ge_of_le (L := Λf ((c:ℂ) + ↑t * I)) (hA t)]
    have hC₂ : ‖deriv Λf ((c:ℂ) + t * I)‖ ≤ |C₂| / 2 :=
      (hder t ht2).trans ((div_le_div_of_nonneg_right (le_abs_self C₂) (by linarith)).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) ht2))
    have hnum : ‖deriv Λf ((c:ℂ) + ↑t * I) + Bfn ((c:ℂ) + ↑t * I)‖ ≤ |C₂| / 2 + B₀ :=
      (norm_add_le _ _).trans (add_le_add hC₂ (hB t))
    exact (div_le_div_of_nonneg_left (norm_nonneg _) one_pos hden).trans (by rwa [div_one])
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := -t₀) (b := t₀)).exists_bound_of_continuousOn
    (h.continuous_derivE_div_E_line hE).continuousOn
  refine ⟨max M (|C₂| / 2 + B₀), le_max_of_le_right (by positivity), fun t => ?_⟩
  rcases le_or_gt t₀ t with h1 | h1
  · exact (hlarge t h1).trans (le_max_right _ _)
  rcases le_or_gt t₀ (-t) with h2 | h2
  · have := h.derivE_div_E_conj (t := -t) (by linarith [le_max_left (2:ℝ) (Real.exp (2 * (A₀ + |C₁| + 1)))])
    simp only [neg_neg] at this
    rw [show ((c:ℂ) + t * I) = ((c:ℂ) + ((t:ℝ):ℂ) * I) from rfl, this, Complex.norm_conj]
    exact (hlarge (-t) h2).trans (le_max_right _ _)
  · exact (hM t ⟨by linarith, h1.le⟩).trans (le_max_left _ _)

/-- **the freezing estimate on the line**: for T ≥ T₀, τ ≥ T, t ≥ T/4,
‖E′/E(c+it) − B(c+it)/(Λ⋆(τ) − A(c+it))‖ ≤ C (|t − τ| + 1)/(T log T). -/
theorem ArchLineData.freeze_on_line (h : ArchLineData c Λf Lpar) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ 8 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ τ t : ℝ, T ≤ τ → T / 4 ≤ t →
      ‖deriv (EofL Λf) ((c:ℂ) + t * I) / EofL Λf ((c:ℂ) + t * I)
          - Bfn ((c:ℂ) + t * I) / (Lpar τ - Afn ((c:ℂ) + t * I))‖
        ≤ C * (|t - τ| + 1) / (T * Real.log T) := by
  obtain ⟨A₀, hA0, hA⟩ := norm_Afn_le_at h.one_lt
  obtain ⟨B₀, hB0, hB⟩ := norm_Bfn_le_at h.one_lt
  obtain ⟨C₁, hlow⟩ := h.lower
  obtain ⟨C₂, hder⟩ := h.deriv_le
  obtain ⟨C₃, htwo⟩ := h.two_pt
  obtain ⟨C₄, hlowp⟩ := h.lower_par
  set K : ℝ := A₀ + |C₁| + |C₄| + 2
  refine ⟨16 * |C₂| + 64 * B₀ * |C₃|, max 8 (Real.exp (4 * K)), by positivity, le_max_left _ _,
    fun T hT τ t hτ ht => ?_⟩
  have hT8 : 8 ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have ht2 : 2 ≤ t := by linarith
  have hτ2 : 2 ≤ τ := by linarith
  have hlogT : 4 * K ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
  have hlogT1 : 1 ≤ Real.log T := by nlinarith [abs_nonneg C₁, abs_nonneg C₄]
  have hlogt : Real.log T - 2 ≤ Real.log t := by
    have := Real.log_le_log (by positivity) ht
    rw [Real.log_div hT0.ne' (by norm_num)] at this; linarith [log_four_le_two]
  have hlogτ : Real.log T ≤ Real.log τ := Real.log_le_log hT0 hτ
  set s : ℂ := (c:ℂ) + t * I with hs
  have hL : Real.log T / 4 ≤ ‖Λf s‖ - A₀ := by
    have := hlow t ht2; rw [← hs] at this; nlinarith [le_abs_self C₁, abs_nonneg C₄]
  have hΛ : Real.log T / 4 ≤ ‖Lpar τ‖ - A₀ := by nlinarith [hlowp τ hτ2, le_abs_self C₄, abs_nonneg C₁]
  have hq : 0 < Real.log T / 4 := by positivity
  rw [h.derivE_div_E_eq, ← hs]
  refine (freeze_bound (L' := deriv Λf s) (hA t) (hB t) (by linarith) (by linarith)).trans ?_
  have h1 : ‖deriv Λf s‖ / (‖Λf s‖ - A₀) ≤ 16 * |C₂| / (T * Real.log T) :=
    calc ‖deriv Λf s‖ / (‖Λf s‖ - A₀) ≤ (|C₂| / t) / (Real.log T / 4) :=
          div_le_div₀ (by positivity) ((hder t ht2).trans (div_le_div_of_nonneg_right (le_abs_self C₂) (by linarith))) hq hL
      _ = 4 * |C₂| / (t * Real.log T) := by field_simp
      _ ≤ 16 * |C₂| / (T * Real.log T) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [mul_nonneg (abs_nonneg C₂) (show 0 ≤ Real.log T by linarith)]
  have h2 : B₀ * ‖Λf s - Lpar τ‖ / ((‖Λf s‖ - A₀) * (‖Lpar τ‖ - A₀))
      ≤ 64 * B₀ * |C₃| * (|t - τ| + 1) / (T * Real.log T) := by
    have hd : ‖Λf s - Lpar τ‖ ≤ |C₃| * (|t - τ| + 1) / min t τ :=
      (htwo t τ ht2 hτ2).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (le_min (by linarith) (by linarith)))
    have hmin : T / 4 ≤ min t τ := le_min ht (by linarith)
    calc B₀ * ‖Λf s - Lpar τ‖ / ((‖Λf s‖ - A₀) * (‖Lpar τ‖ - A₀))
        ≤ B₀ * (|C₃| * (|t - τ| + 1) / min t τ) / ((Real.log T / 4) * (Real.log T / 4)) :=
          div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hd hB0) (by positivity)
            (mul_le_mul hL hΛ hq.le (by linarith))
      _ ≤ B₀ * (|C₃| * (|t - τ| + 1) / (T / 4)) / ((Real.log T / 4) * (Real.log T / 4)) := by gcongr
      _ = 64 * B₀ * |C₃| * (|t - τ| + 1) / (T * (Real.log T * Real.log T)) := by field_simp; ring
      _ ≤ 64 * B₀ * |C₃| * (|t - τ| + 1) / (T * Real.log T) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_left (by nlinarith) hT0.le)
  calc _ ≤ 16 * |C₂| / (T * Real.log T) + 64 * B₀ * |C₃| * (|t - τ| + 1) / (T * Real.log T) := add_le_add h1 h2
    _ ≤ (16 * |C₂| + 64 * B₀ * |C₃|) * (|t - τ| + 1) / (T * Real.log T) := by
        rw [← add_div]
        exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (abs_nonneg C₂) (abs_nonneg (t - τ))]) (by positivity)

/-- the frozen object B/(Λ⋆(τ) − A(c+it)) is uniformly small on the line: ‖B/(Λ⋆(τ) − A(c+it))‖ ≤ 4B₀/log T. -/
theorem ArchLineData.frozen_uniform (h : ArchLineData c Λf Lpar) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ 8 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ τ t : ℝ, T ≤ τ →
      ‖Bfn ((c:ℂ) + t * I) / (Lpar τ - Afn ((c:ℂ) + t * I))‖ ≤ C / Real.log T := by
  obtain ⟨A₀, hA0, hA⟩ := norm_Afn_le_at h.one_lt
  obtain ⟨B₀, hB0, hB⟩ := norm_Bfn_le_at h.one_lt
  obtain ⟨C₄, hlowp⟩ := h.lower_par
  set K : ℝ := A₀ + |C₄| + 2 with hK
  refine ⟨4 * B₀, max 8 (Real.exp (4 * K)), by positivity, le_max_left _ _, fun T hT τ t hτ => ?_⟩
  have hT8 : 8 ≤ T := (le_max_left _ _).trans hT
  have hlogT : 4 * K ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
  have hlogτ : Real.log T ≤ Real.log τ := Real.log_le_log (by linarith) hτ
  have hΛ : Real.log T / 4 ≤ ‖Lpar τ‖ - A₀ := by
    nlinarith [hlowp τ (by linarith), le_abs_self C₄, abs_nonneg C₄]
  have hq : 0 < Real.log T / 4 := by nlinarith [abs_nonneg C₄]
  rw [norm_div]
  calc ‖Bfn ((c:ℂ) + ↑t * I)‖ / ‖Lpar τ - Afn ((c:ℂ) + ↑t * I)‖
      ≤ B₀ / (Real.log T / 4) := div_le_div₀ hB0 (hB t) hq (hΛ.trans (norm_sub_ge_of_le (hA t)))
    _ = 4 * B₀ / Real.log T := by field_simp

end generic

/-! ## 7. The ξ′ instance: (c, Λ, Λ⋆) = (5/4, L, L⋆); the uniform bound for E′/E under (F2) and the freezing estimate -/

section uniform

theorem differentiableOn_Lfn : DifferentiableOn ℂ Lfn {s : ℂ | 1 < s.re} :=
  fun _ hs => (differentiableAt_Lfn hs).differentiableWithinAt

theorem analyticAt_Lfn_of_one_lt {s : ℂ} (hs : 1 < s.re) : AnalyticAt ℂ Lfn s :=
  differentiableOn_Lfn.analyticAt (isOpen_one_lt_re.mem_nhds hs)

theorem continuous_line_54 : Continuous (fun t : ℝ => ((5/4:ℝ):ℂ) + t * I) := by fun_prop

theorem xiDeriv_ne_zero_line (hF2 : XiDerivZerosInStrip) (t : ℝ) :
    xiDeriv (((5/4:ℝ):ℂ) + t * I) ≠ 0 := fun h => by
  have := (hF2 _ h).2; rw [re_54] at this; norm_num at this

theorem norm_Lfn_ge' {t : ℝ} (ht : 2 ≤ t) : Real.log t / 2 - 5 ≤ ‖Lfn (((5/4:ℝ):ℂ) + t * I)‖ := by
  have h := norm_Lfn_ge ht
  have ht0 : 0 < t := by linarith
  rw [Real.log_div ht0.ne' (by positivity)] at h
  have : 8 / t ≤ 4 := by rw [div_le_iff₀ ht0]; linarith
  linarith [log_two_pi_le_two]

theorem norm_Lstar_ge' {τ : ℝ} (hτ : 0 < τ) : Real.log τ / 2 - 1 ≤ ‖Lstar τ‖ := by
  have h := norm_Lstar_ge τ
  rw [Real.log_div hτ.ne' (by positivity)] at h
  linarith [log_two_pi_le_two]

/-- L(conj z) = conj L(z) (everywhere; Γℝ and 1/s, 1/(s−1) are real on ℝ). -/
theorem Lfn_conj (z : ℂ) : Lfn (conj z) = conj (Lfn z) := by
  unfold Lfn
  rw [Zeta23.RvM.logDeriv_Gammaℝ_conj, map_add, map_add, map_div₀, map_div₀, map_one, map_sub, map_one]

/-- **the archimedean line data for ξ′**: (c, Λ, Λ⋆) = (5/4, L, L⋆). -/
theorem archLineData_Lfn : ArchLineData (5/4) Lfn Lstar where
  one_lt := by norm_num
  le := by norm_num
  analytic := fun t => analyticAt_Lfn_of_one_lt (one_lt_re_54 t)
  conj_symm := fun z _ _ => Lfn_conj z
  two_pt := ⟨8, fun t τ ht hτ => (norm_Lfn_sub_Lstar_le ht hτ).trans <| by
    have hm : 0 < min t τ := lt_min (by linarith) (by linarith)
    rw [div_le_div_iff₀ (by positivity) hm]; nlinarith [abs_nonneg (t - τ)]⟩
  deriv_le := ⟨3, fun t ht => by
    simpa [abs_of_pos (by linarith : (0:ℝ) < t)] using
      norm_deriv_Lfn_le (t := t) (by rwa [abs_of_pos (by linarith)])⟩
  lower := ⟨5, fun _ ht => norm_Lfn_ge' ht⟩
  lower_par := ⟨1, fun _ hτ => norm_Lstar_ge' (by linarith)⟩

/-- continuity of t ↦ E′/E(5/4+it) given ξ′ ≠ 0 on the line. -/
theorem continuous_derivE_div_E_line (hne : ∀ t : ℝ, xiDeriv (((5/4:ℝ):ℂ) + t * I) ≠ 0) :
    Continuous (fun t : ℝ => deriv Efn (((5/4:ℝ):ℂ) + t * I) / Efn (((5/4:ℝ):ℂ) + t * I)) :=
  archLineData_Lfn.continuous_derivE_div_E_line fun t => Efn_ne_zero (one_lt_re_54 t) (hne t)

/-- **uniform bound for E′/E on Re s = 5/4 under (F2)** — instance of ArchLineData.derivE_div_E_uniform. -/
theorem derivE_div_E_uniform (hF2 : XiDerivZerosInStrip) :
    ∃ CE : ℝ, 0 ≤ CE ∧ ∀ t : ℝ,
      ‖deriv Efn (((5/4:ℝ):ℂ) + t * I) / Efn (((5/4:ℝ):ℂ) + t * I)‖ ≤ CE :=
  archLineData_Lfn.derivE_div_E_uniform fun t => Efn_ne_zero (one_lt_re_54 t) (xiDeriv_ne_zero_line hF2 t)

/-- **the freezing estimate on the line** [XF′ Lemma 2.4, at σ = 5/4] — instance of ArchLineData.freeze_on_line:
there are C, T₀ such that for T ≥ T₀, τ ≥ T and t ≥ T/4,
‖E′/E(5/4+it) − B(5/4+it)/(L⋆(τ) − A(5/4+it))‖ ≤ C (|t − τ| + 1)/(T log T). -/
theorem freeze_on_line :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ 8 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ τ t : ℝ, T ≤ τ → T / 4 ≤ t →
      ‖deriv Efn (((5/4:ℝ):ℂ) + t * I) / Efn (((5/4:ℝ):ℂ) + t * I)
          - Bfn (((5/4:ℝ):ℂ) + t * I) / (Lstar τ - Afn (((5/4:ℝ):ℂ) + t * I))‖
        ≤ C * (|t - τ| + 1) / (T * Real.log T) :=
  archLineData_Lfn.freeze_on_line

/-- the frozen object is uniformly small on the line — instance of `ArchLineData.frozen_uniform`. -/
theorem frozen_uniform :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ 8 ≤ T₀ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ τ t : ℝ, T ≤ τ →
      ‖Bfn (((5/4:ℝ):ℂ) + t * I) / (Lstar τ - Afn (((5/4:ℝ):ℂ) + t * I))‖ ≤ C / Real.log T :=
  archLineData_Lfn.frozen_uniform

end uniform

end XiPrime
end Zeta23
