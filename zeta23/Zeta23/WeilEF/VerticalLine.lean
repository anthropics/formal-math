/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/VerticalLine.lean.  Vertical-line integrals for the EF contour.

KEY DEVICE (no contour shifting needed on the prime side): for s = c + it on a vertical line,
H(s) := h((s−1/2)/i) = paperFT k (t − i·b) with b := c − 1/2, and
  paperFT k (t − i·b) = paperFT k_b t,  where k_b(u) := k(u)·e^{b·u}  (the TILTED test function,
still C_c²).  Hence the line integral (1/2π)∫ H(c+it)·n^{−c−it} dt is, by Fourier inversion of
k_b (Zeta23.EF.paper_inversion, proved in Zeta23/ExplicitFormula.lean, with integrability from
Zeta23/ExplicitFormula/Bridge.lean's integrable_fourier_of_contDiff_two),
  n^{−c}·k_b(log n) = n^{−c}·k(log n)·n^{b} = n^{−1/2}·k(log n).
Summing against −ζ'/ζ(c+it) = Σ Λ(n)n^{−c−it} (Mathlib LSeries, 1 < c) with a dominated
tsum/integral swap (domination: ‖paperFT k_b t‖(1+t²) ≤ ‖k_b‖₁+‖k_b''‖₁ from
Zeta23.EF.norm_paperFT_mul_one_add_sq_le × Σ Λ(n)n^{−c} < ∞) gives the prime side.
-/
import Zeta23.WeilEF.XiLogDeriv
import Zeta23.GammaFacts.StirlingVert
import Mathlib.NumberTheory.LSeries.Dirichlet
import Zeta23.ExplicitFormula.Bridge
import Zeta23.WeilEF.GammaRBracket
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Normed.Group.FunctionSeries

noncomputable section

namespace Zeta23
namespace WeilEF

open Complex MeasureTheory
open scoped ArithmeticFunction

/-- The test function on vertical lines: H(s) := h((s − 1/2)/i). -/
def Hfn (k : ℝ → ℂ) (s : ℂ) : ℂ := paperFT k ((s - 1/2) / I)

/-- The tilted test function k_b(u) := k(u)·e^{b u}. -/
def tilt (k : ℝ → ℂ) (b : ℝ) : ℝ → ℂ := fun u => k u * (Real.exp (b * u) : ℂ)

theorem tilt_contDiff {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (b : ℝ) : ContDiff ℝ 2 (tilt k b) :=
  hk.mul (Complex.ofRealCLM.contDiff.comp ((Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).of_le le_top))

theorem tilt_hasCompactSupport {k : ℝ → ℂ} (hk : HasCompactSupport k) (b : ℝ) :
    HasCompactSupport (tilt k b) := hk.mul_right

/-- On the line Re s = c: H(c+it) = paperFT (tilt k (c − 1/2)) t. -/
theorem Hfn_line (k : ℝ → ℂ) (c t : ℝ) :
    Hfn k (c + t * I) = paperFT (tilt k (c - 1/2)) t := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have harg : I * ((↑c + ↑t * I - 1/2) / I) * ↑u = (((c - 1/2) * u : ℝ) : ℂ) + I * ↑t * ↑u := by
    field_simp [I_ne_zero]; push_cast; ring
  dsimp only [tilt]; rw [harg, Complex.exp_add, ← Complex.ofReal_exp]; ring

/-- Tilted inversion: (1/2π)∫ paperFT (tilt k b) t · e^{−i t y} dt = k(y)·e^{b y}. -/
theorem tilted_inversion {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    (b y : ℝ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, paperFT (tilt k b) t * cexp (-I * t * y)
      = k y * (Real.exp (b * y) : ℂ) :=
  (Zeta23.EF.paper_inversion (tilt_contDiff hk b).continuous
    ((tilt_contDiff hk b).continuous.integrable_of_hasCompactSupport (tilt_hasCompactSupport hkc b))
    (Zeta23.EF.integrable_fourier_of_contDiff_two (tilt_contDiff hk b) (tilt_hasCompactSupport hkc b)) y).symm


section LSeriesLine
variable (a : ℕ → ℂ) (c : ℝ)

/-- The L-series term on the vertical line `Re s = c`, factored as `a n · n^{-c} · e^{-it log n}`. -/
theorem LSeries_term_line (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    LSeries.term a ((c : ℂ) + t * I) n
      = a n * ((((n : ℝ) ^ (-c) : ℝ)) : ℂ) * cexp (-I * t * Real.log n) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, div_eq_mul_inv, ← Complex.cpow_neg,
    show (-((c : ℂ) + t * I)) = (-(c : ℂ)) + (-(I * t)) by ring, Complex.cpow_add _ _ hnC,
    show (n : ℂ) ^ (-(c : ℂ)) = (((n : ℝ) ^ (-c) : ℝ) : ℂ) by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl,
        show (-(c : ℂ)) = ((-c : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cpow hn0.le],
    Complex.cpow_def_of_ne_zero hnC,
    show Complex.log (n : ℂ) * -(I * t) = -I * t * Real.log n by
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_log hn0.le]; ring]; ring

/-- Norm of the L-series term on the vertical line `Re s = c`. -/
theorem norm_LSeries_term_line (t : ℝ) (n : ℕ) :
    ‖LSeries.term a ((c : ℂ) + t * I) n‖ = if n = 0 then (0 : ℝ) else ‖a n‖ * ((n : ℝ) ^ (-c)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      show ((c : ℂ) + t * I).re = c by simp, if_neg hn,
      Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

/-- Continuity of each L-series term along the vertical line `Re s = c`. -/
theorem continuous_LSeries_term_line (n : ℕ) :
    Continuous (fun t : ℝ => LSeries.term a ((c : ℂ) + t * I) n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [LSeries.term_zero] using continuous_const
  · simp only [LSeries.term_of_ne_zero hn]
    exact continuous_const.div (Continuous.const_cpow (by fun_prop) (Or.inl (by exact_mod_cast hn)))
      (fun _ => cpow_ne_zero_iff.mpr (Or.inl (by exact_mod_cast hn)))

/-- Summable majorant of the vertical-line term norms. -/
theorem summable_coeff_bound (ha : Summable (fun N : ℕ => ‖a N‖ * (N : ℝ) ^ (-c))) :
    Summable (fun n : ℕ => if n = 0 then (0 : ℝ) else ‖a n‖ * ((n : ℝ) ^ (-c))) :=
  (summable_nat_add_iff 1).mp (((summable_nat_add_iff 1).mpr ha).congr fun _ => by simp)

/-- Continuity of `t ↦ LSeries a (c + it)` under absolute convergence. -/
theorem continuous_LSeries_line (ha : Summable (fun N : ℕ => ‖a N‖ * (N : ℝ) ^ (-c))) :
    Continuous (fun t : ℝ => LSeries a ((c : ℂ) + t * I)) :=
  continuous_tsum (continuous_LSeries_term_line a c) (summable_coeff_bound a c ha)
    (fun n t => le_of_eq (norm_LSeries_term_line a c t n))

end LSeriesLine

private lemma integrable_tilt_paperFT {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    (b : ℝ) : Integrable (fun t : ℝ => paperFT (tilt k b) t) :=
  Zeta23.EF.integrable_paperFT_ofReal
    (Zeta23.EF.integrable_fourier_of_contDiff_two (tilt_contDiff hk b) (tilt_hasCompactSupport hkc b))

/-- General per-n vertical-line integral:
`(1/2π) ∫ paperFT (tilt k (c − 1/2)) t · term_n(a, c+it) dt = a_n · n^{-1/2} · k(log n)`. -/
theorem per_n_line_integral_gen {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    (a : ℕ → ℂ) (c : ℝ) (n : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        paperFT (tilt k (c - 1/2)) t * LSeries.term a (c + t * I) n
      = a n / ((Real.sqrt n : ℝ) : ℂ) * k (Real.log n) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [LSeries.term]
  · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    simp_rw [LSeries_term_line a c _ hn.ne']
    rw [show (fun t : ℝ => paperFT (tilt k (c - 1/2)) t * (a n * (((n : ℝ) ^ (-c) : ℝ) : ℂ) * cexp (-I * t * Real.log n)))
          = fun t : ℝ => (a n * (((n : ℝ) ^ (-c) : ℝ) : ℂ)) * (paperFT (tilt k (c - 1/2)) t * cexp (-I * t * Real.log n)) from
          funext fun _ => by ring,
      Zeta23.EF.cintegral_const_mul, mul_left_comm, tilted_inversion hk hkc (c - 1/2) (Real.log n),
      show Real.exp ((c - 1/2) * Real.log n) = (n : ℝ) ^ (c - 1/2) by rw [Real.rpow_def_of_pos hn0]; ring_nf]
    have hpow : (((n : ℝ) ^ (-c) : ℝ) : ℂ) * (((n : ℝ) ^ (c - 1/2) : ℝ) : ℂ) = 1 / ((Real.sqrt n : ℝ) : ℂ) := by
      exact_mod_cast (by rw [← Real.rpow_add hn0, show -c + (c - 1 / 2) = -(1 / 2 : ℝ) by ring,
        Real.rpow_neg hn0.le, Real.sqrt_eq_rpow, ← one_div] : ((n : ℝ) ^ (-c) : ℝ) * (n : ℝ) ^ (c - 1/2) = 1 / Real.sqrt n)
    linear_combination a n * k (Real.log n) * hpow

/-- General tsum/integral swap on `Re s = c` for any absolutely convergent Dirichlet series. -/
theorem line_integral_swap_gen {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    (a : ℕ → ℂ) (c : ℝ) (ha : Summable (fun N : ℕ => ‖a N‖ * (N : ℝ) ^ (-c))) :
    ∫ t : ℝ, (∑' n : ℕ, paperFT (tilt k (c - 1/2)) t * LSeries.term a (c + t * I) n)
      = ∑' n : ℕ, ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t * LSeries.term a (c + t * I) n :=
  (MeasureTheory.hasSum_integral_of_summable_integral_norm
    (fun n => (integrable_tilt_paperFT hk hkc (c - 1/2)).mul_bdd
      (c := if n = 0 then (0 : ℝ) else ‖a n‖ * ((n : ℝ) ^ (-c)))
      (continuous_LSeries_term_line a c n).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => (norm_LSeries_term_line a c t n).le))
    (((summable_coeff_bound a c ha).mul_left (∫ t : ℝ, ‖paperFT (tilt k (c - 1/2)) t‖)).congr fun n => by
      rw [← integral_mul_const]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only [norm_mul, norm_LSeries_term_line]))).tsum_eq.symm

/-- **General Dirichlet-line integral**:
`(1/2π) ∫_ℝ H(c+it) · L(a, c+it) dt = Σ_N a_N N^{-1/2} k(log N)`, plus integrability. -/
theorem dirichlet_line {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) (c : ℝ)
    (a : ℕ → ℂ) (ha : Summable (fun N : ℕ => ‖a N‖ * (N : ℝ) ^ (-c))) :
    Integrable (fun t : ℝ => Hfn k ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I)) ∧
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, Hfn k ((c : ℂ) + t * I) * LSeries a ((c : ℂ) + t * I))
      = ∑' N : ℕ, a N / ((Real.sqrt N : ℝ) : ℂ) * k (Real.log N) := by
  refine ⟨((integrable_tilt_paperFT hk hkc (c - 1/2)).congr
      (Filter.Eventually.of_forall fun t => (Hfn_line k c t).symm)).mul_bdd
      (c := ∑' n : ℕ, (if n = 0 then (0 : ℝ) else ‖a n‖ * ((n : ℝ) ^ (-c))))
      (continuous_LSeries_line a c ha).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t =>
        (norm_tsum_le_tsum_norm ((summable_coeff_bound a c ha).congr fun n => (norm_LSeries_term_line a c t n).symm)).trans_eq
          (tsum_congr fun n => norm_LSeries_term_line a c t n)), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall fun t => by rw [Hfn_line, LSeries, ← tsum_mul_left]),
    line_integral_swap_gen hk hkc a c ha, ← tsum_mul_left]
  exact tsum_congr fun n => per_n_line_integral_gen hk hkc a c n

/-- Step 1 (pointwise on the line): the integrand is the tsum of tilted-transform × L-series
terms.  −ζ'/ζ = LSeries ↗Λ on Re s > 1 (Mathlib), then distribute paperFT (tilt k b) t. -/
theorem integrand_eq_tsum {k : ℝ → ℂ} {c : ℝ} (hc1 : 1 < c) (t : ℝ) :
    Hfn k (c + t * I) * (-logDeriv riemannZeta (c + t * I))
      = ∑' n : ℕ, paperFT (tilt k (c - 1/2)) t * LSeries.term (fun n => (Λ n : ℂ)) (c + t * I) n := by
  have h1 : -logDeriv riemannZeta ((c : ℂ) + t * I) = LSeries (fun n => (Λ n : ℂ)) ((c : ℂ) + t * I) := by
    rw [logDeriv, Pi.div_apply, ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div (by simpa using hc1)]; ring
  rw [Hfn_line, h1, LSeries, ← tsum_mul_left]

/-- Step 2 (per-n line integral): specialization of `per_n_line_integral_gen` to `Λ`. -/
theorem per_n_line_integral {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (n : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        paperFT (tilt k (c - 1/2)) t * LSeries.term (fun n => (Λ n : ℂ)) (c + t * I) n
      = ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) := by
  simpa [Complex.ofReal_div] using per_n_line_integral_gen hk hkc (fun n => (Λ n : ℂ)) c n

/-- Summability of `‖a n * Λ n‖ · n^{-c}` for `‖a n‖ ≤ 1` and `1 < c`. -/
private lemma summable_twist_vonMangoldt (a : ℕ → ℂ) (ha : ∀ n : ℕ, ‖a n‖ ≤ 1)
    {c : ℝ} (hc1 : 1 < c) :
    Summable (fun n : ℕ => ‖a n * (Λ n : ℂ)‖ * (n : ℝ) ^ (-c)) := by
  refine (summable_nat_add_iff 1).mp (Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    ((summable_nat_add_iff 1).mpr (summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_vonMangoldt (s := (c : ℂ)) (by simpa using hc1)))))
  rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div, norm_mul,
    Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Complex.ofReal_re,
    Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (ha (n + 1))) (by positivity)

/-- Step 3 (tsum/integral swap, with any bounded twist `‖a n‖ ≤ 1`): specialization of
`line_integral_swap_gen`. -/
theorem line_integral_swap_twist (a : ℕ → ℂ) (ha : ∀ n : ℕ, ‖a n‖ ≤ 1)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) :
    ∫ t : ℝ, (∑' n : ℕ, paperFT (tilt k (c - 1/2)) t
        * LSeries.term (fun n => a n * (Λ n : ℂ)) (((c : ℝ) : ℂ) + t * I) n)
      = ∑' n : ℕ, ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t
        * LSeries.term (fun n => a n * (Λ n : ℂ)) (((c : ℝ) : ℂ) + t * I) n :=
  line_integral_swap_gen hk hkc (fun n => a n * (Λ n : ℂ)) c (summable_twist_vonMangoldt a ha hc1)

/-- Step 3 (tsum/integral swap): untwisted specialization of `line_integral_swap_twist`. -/
theorem line_integral_swap {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) :
    ∫ t : ℝ, (∑' n : ℕ, paperFT (tilt k (c - 1/2)) t
        * LSeries.term (fun n => (Λ n : ℂ)) (c + t * I) n)
      = ∑' n : ℕ, ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t
        * LSeries.term (fun n => (Λ n : ℂ)) (c + t * I) n := by
  simpa using line_integral_swap_twist (fun _ => (1 : ℂ)) (fun _ => by simp) hk hkc hc1

/-- **Prime side on Re s = c ∈ (1, 3/2]**: specialization of `dirichlet_line` to `Λ`. -/
theorem prime_side_line {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hfn k (c + t * I) * (-logDeriv riemannZeta (c + t * I))
      = ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) := by
  have ha : Summable (fun n : ℕ => ‖(Λ n : ℂ)‖ * (n : ℝ) ^ (-c)) := by
    simpa using summable_twist_vonMangoldt (fun _ => 1) (fun _ => by simp) hc1
  have h1 : ∀ t : ℝ, Hfn k (c + t * I) * (-logDeriv riemannZeta (c + t * I))
      = Hfn k (c + t * I) * LSeries (fun n => (Λ n : ℂ)) (c + t * I) := fun t => by
    rw [integrand_eq_tsum hc1 t, Hfn_line, LSeries, ← tsum_mul_left]
  rw [integral_congr_ae (Filter.Eventually.of_forall h1), (dirichlet_line hk hkc c _ ha).2]
  exact tsum_congr fun n => by simp [Complex.ofReal_div]

/-- Coarse digamma growth on the wide right half-plane strip `1/4 ≤ Re s ≤ 2`
(consumed by both the ζ and χ Γℝ line shifts and horizontal-segment estimates). -/
theorem digamma_growth_wide : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 2 →
    ‖Complex.digamma s‖ ≤ C * Real.log (2 + |s.im|) := by
  have hne : ∀ {w : ℂ}, 0 < w.re → ∀ m : ℕ, w ≠ -(m : ℂ) := fun hw m h => by
    rw [h] at hw; simp only [Complex.neg_re, Complex.natCast_re] at hw; nlinarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨M, hM⟩ := (isCompact_Icc.reProdIm isCompact_Icc : IsCompact (Complex.reProdIm (Set.Icc (1/4 : ℝ) 2) (Set.Icc (-(1/2) : ℝ) (1/2)))).exists_bound_of_continuousOn
    fun s hs => by
      have hs0 : 0 < s.re := by linarith [(Complex.mem_reProdIm.mp hs).1.1]
      have hΓan : AnalyticAt ℂ Complex.Gamma s := Complex.analyticAt_iff_eventually_differentiableAt.mpr <| by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs0] with w hw
        exact Complex.differentiableAt_Gamma w (hne hw)
      exact (show AnalyticAt ℂ Complex.digamma s from (hΓan.deriv.div hΓan (Complex.Gamma_ne_zero (hne hs0))).congr
        (Filter.Eventually.of_forall fun w => by simp [Complex.digamma_def, logDeriv_apply])).differentiableAt.continuousAt.continuousWithinAt
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set K₀ : ℝ := 14 + Real.pi + Real.log 4 with hK₀
  refine ⟨max (M / Real.log 2) (1 + K₀ / Real.log 2) + 1, by positivity, fun s hre1 hre2 => ?_⟩
  have hlogmono : Real.log 2 ≤ Real.log (2 + |s.im|) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  rcases le_or_gt (|s.im|) (1/2) with him | him
  · exact (hM s (Complex.mem_reProdIm.mpr ⟨⟨hre1, hre2⟩, abs_le.mp him⟩)).trans <|
      (by field_simp : M = (M / Real.log 2) * Real.log 2).trans_le <|
        mul_le_mul (by linarith [le_max_left (M / Real.log 2) (1 + K₀ / Real.log 2)]) hlogmono hlog2.le (by positivity)
  · have hst := Zeta23.StirlingVert.digamma_stirling (w := s) (by linarith) him.le
    have hsnorm_lo : (1/4 : ℝ) ≤ ‖s‖ := hre1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
    have hsnorm_hi : ‖s‖ ≤ 2 + |s.im| := (Complex.norm_le_abs_re_add_abs_im s).trans (by linarith [abs_le.mpr ⟨by linarith, hre2⟩])
    have hlog_s : ‖Complex.log s‖ ≤ |Real.log ‖s‖| + Real.pi :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by rw [Complex.log_re, Complex.log_im]; linarith [Complex.abs_arg_le_pi s])
    have hlog_abs : |Real.log ‖s‖| ≤ Real.log 4 + Real.log (2 + |s.im|) := by
      rcases le_or_gt (Real.log ‖s‖) 0 with hneg | hpos
      · have h1 := Real.log_le_log (by norm_num) hsnorm_lo
        rw [show (1/4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv] at h1
        rw [abs_of_nonpos hneg]; linarith
      · rw [abs_of_pos hpos]; linarith [Real.log_le_log (by linarith) hsnorm_hi, Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)]
    have hinv_s : ‖(1/2 : ℂ) / s‖ ≤ 2 := by
      rw [norm_div, show ‖(1/2 : ℂ)‖ = 1/2 by norm_num, div_le_iff₀ (by linarith)]; linarith
    have him2 : 3 / s.im ^ 2 ≤ 12 := by
      rw [div_le_iff₀ (by nlinarith [abs_nonneg s.im, sq_abs s.im])]; nlinarith [abs_nonneg s.im, sq_abs s.im]
    have htri : ‖Complex.digamma s‖ ≤ ‖Complex.digamma s - Complex.log s + (1/2 : ℂ) / s‖ + ‖Complex.log s‖ + ‖(1/2 : ℂ) / s‖ := by
      nth_rw 1 [show Complex.digamma s = (Complex.digamma s - Complex.log s + (1/2 : ℂ) / s) + Complex.log s - (1/2 : ℂ) / s by ring]
      exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have htot : ‖Complex.digamma s‖ ≤ Real.log (2 + |s.im|) + (K₀ / Real.log 2) * Real.log 2 := by
      rw [div_mul_cancel₀ _ hlog2.ne', hK₀]; linarith
    nlinarith [mul_le_mul_of_nonneg_left hlogmono (div_nonneg (show (0:ℝ) ≤ K₀ by positivity) hlog2.le),
      le_max_right (M / Real.log 2) (1 + K₀ / Real.log 2)]

/-- Coarse digamma growth on `1/4 ≤ Re s ≤ 1` (specialization of `digamma_growth_wide`). -/
theorem digamma_growth_strip : ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, 1/4 ≤ s.re → s.re ≤ 1 →
    ‖Complex.digamma s‖ ≤ C * Real.log (2 + |s.im|) := by
  obtain ⟨C, hC, h⟩ := digamma_growth_wide
  exact ⟨C, hC, fun s h1 h2 => h s h1 (by linarith)⟩

/-- continuity ⇒ integrability on vertical lines under a majorant (used by vertical_line_shift). -/
lemma integrable_line {f : ℂ → ℂ} {σ : ℝ} (hf : ∀ t : ℝ, DifferentiableAt ℂ f (σ + t * I))
    {φ : ℝ → ℝ} (hφ : Integrable φ) (hb : ∀ t : ℝ, ‖f (σ + t * I)‖ ≤ φ t) :
    Integrable (fun t : ℝ => f (σ + t * I)) :=
  hφ.mono' (continuous_iff_continuousAt.mpr fun t =>
    ContinuousAt.comp_of_eq (hf t).continuousAt (by fun_prop : Continuous fun t : ℝ => (σ : ℂ) + t * I).continuousAt rfl).aestronglyMeasurable
    (Filter.Eventually.of_forall hb)

/-- General vertical-line shift for an analytic function with an integrable, uniformly-decaying
majorant on a closed strip (Cauchy on rectangles + horizontal vanishing + dominated limits).
Proof route: RectangleIntegral machinery (HolomorphicOn.vanishesOnRectangle). -/
theorem vertical_line_shift {f : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → DifferentiableAt ℂ f s)
    {φ : ℝ → ℝ} (hφ : Integrable φ)
    (hbound : ∀ (σ t : ℝ), a ≤ σ → σ ≤ b → ‖f (σ + t * I)‖ ≤ φ t)
    (hφtop : Filter.Tendsto φ Filter.atTop (nhds 0))
    (hφbot : Filter.Tendsto φ Filter.atBot (nhds 0)) :
    ∫ t : ℝ, f (b + t * I) = ∫ t : ℝ, f (a + t * I) := by
  have hint : ∀ σ : ℝ, a ≤ σ → σ ≤ b → Integrable (fun t : ℝ => f (σ + t * I)) := fun σ h1 h2 =>
    integrable_line (fun t => hf _ (by simp [h1]) (by simp [h2])) hφ (fun t => hbound σ t h1 h2)
  have hrect : ∀ R : ℝ, (∫ y in (-R)..R, f (b + y * I)) - (∫ y in (-R)..R, f (a + y * I))
      = -I * ((∫ x in a..b, f (x + R * I)) - (∫ x in a..b, f (x + (-R) * I))) := fun R => by
    have H := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
      ((a : ℂ) + (-R : ℝ) * I) ((b : ℂ) + (R : ℝ) * I) (fun z hz => by
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero, Set.uIcc_of_le hab] at hz
        exact (hf z hz.1.1 hz.1.2).differentiableWithinAt)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add, smul_eq_mul] at H
    push_cast at H ⊢
    linear_combination -I * H + ((∫ y in (-R)..R, f (b + y * I)) - (∫ y in (-R)..R, f (a + y * I))) * I_sq
  have hhoriz : ∀ y : ℝ, ‖∫ x in a..b, f (x + y * I)‖ ≤ φ y * (b - a) := fun y =>
    (intervalIntegral.norm_integral_le_of_norm_le_const (C := φ y) fun x hx =>
      hbound x y (Set.uIoc_of_le hab ▸ hx).1.le (Set.uIoc_of_le hab ▸ hx).2).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.mpr hab)])
  have hsmall : ∀ R : ℝ, ‖(∫ y in (-R)..R, f (b + y * I)) - (∫ y in (-R)..R, f (a + y * I))‖
      ≤ (b - a) * (φ R + φ (-R)) := fun R => by
    rw [hrect R, norm_mul, norm_neg, Complex.norm_I, one_mul]
    exact (norm_sub_le _ _).trans ((add_le_add (hhoriz R) (by simpa using hhoriz (-R))).trans_eq (by ring))
  exact sub_eq_zero.mp <| tendsto_nhds_unique
    ((intervalIntegral_tendsto_integral (hint b hab le_rfl) Filter.tendsto_neg_atTop_atBot Filter.tendsto_id).sub
      (intervalIntegral_tendsto_integral (hint a le_rfl hab) Filter.tendsto_neg_atTop_atBot Filter.tendsto_id))
    (tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ => norm_nonneg _) hsmall
      (by simpa using (hφtop.add (hφbot.comp Filter.tendsto_neg_atTop_atBot)).const_mul (b - a)))


/-- paperFT of a continuous compactly supported function is entire (differentiation under the
integral sign); needed for all contour arguments (H = Hfn k analytic in s). -/
theorem differentiable_paperFT {k : ℝ → ℂ} (hk : Continuous k) (hkc : HasCompactSupport k) :
    Differentiable ℂ (paperFT k) := by
  intro z₀
  obtain ⟨Λ₁, hΛ₁⟩ := Zeta23.EF.exists_abs_le_of_hasCompactSupport hkc
  have hΛ₀0 : (0:ℝ) ≤ max Λ₁ 0 := le_max_right _ _
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (s := Metric.ball z₀ 1) (x₀ := z₀)
    (F := fun z (u : ℝ) => k u * cexp (I * z * u))
    (F' := fun z (u : ℝ) => k u * ((I : ℂ) * u) * cexp (I * z * u))
    (bound := fun u : ℝ => ‖k u‖ * (max Λ₁ 0 * Real.exp ((‖z₀‖ + 1) * max Λ₁ 0)))
    (Metric.ball_mem_nhds z₀ one_pos)
    (Filter.Eventually.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) hkc.mul_right)
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Filter.Eventually.of_forall fun u z hz => ?_)
    ((hk.norm.integrable_of_hasCompactSupport hkc.norm).mul_const _)
    (Filter.Eventually.of_forall fun u z _ => ?_)
  · exact ⟨_, key.2.hasFDerivAt⟩
  · rcases eq_or_ne (k u) 0 with hku | hku
    · simp [hku]
    · have hu : |u| ≤ max Λ₁ 0 := (hΛ₁ u hku).trans (le_max_left _ _)
      have hz' : ‖z‖ ≤ ‖z₀‖ + 1 := by
        rw [Metric.mem_ball, Complex.dist_eq] at hz; linarith [norm_sub_norm_le z z₀]
      rw [norm_mul, norm_mul, Complex.norm_exp, mul_assoc]
      have h1 : ‖(I : ℂ) * u‖ ≤ max Λ₁ 0 := by simpa [norm_mul] using hu
      have h2 : (I * z * u).re ≤ (‖z₀‖ + 1) * max Λ₁ 0 := by
        rw [show (I * z * u).re = -(z.im * u) by simp [Complex.mul_re, Complex.mul_im]]
        exact (neg_le_abs _).trans ((abs_mul _ _).le.trans (mul_le_mul ((Complex.abs_im_le_norm z).trans hz') hu (abs_nonneg _) (by positivity)))
      exact mul_le_mul_of_nonneg_left (mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_nonneg _) hΛ₀0) (norm_nonneg _)
  · exact ((((hasDerivAt_id z).const_mul (I : ℂ)).mul_const (u : ℂ)).cexp.const_mul (k u)).congr_deriv (by simp only [id_eq]; ring)

/-- log(2+x)/(1+x²) ≤ 6 (1+x)^{−3/2} for x ≥ 0. -/
lemma log_two_add_div_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log (2 + x) / (1 + x ^ 2) ≤ 6 * (1 + x) ^ (-(3 / 2 : ℝ)) := by
  have hlog : Real.log (2 + x) ≤ 3 * (1 + x) ^ (1 / 2 : ℝ) := by
    have h1 := Real.log_le_rpow_div (show (0:ℝ) ≤ 2 + x by linarith) (show (0:ℝ) < 1/2 by norm_num)
    have h2 := Real.rpow_le_rpow (by linarith) (show 2 + x ≤ (9/4) * (1 + x) by linarith) (by norm_num : (0:ℝ) ≤ 1/2)
    rw [Real.mul_rpow (by norm_num) (by linarith),
      show ((9:ℝ)/4) ^ (1/2:ℝ) = 3/2 by rw [show (9:ℝ)/4 = (3/2) ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num] at h2
    linarith
  have hsq : 1 / (1 + x ^ 2) ≤ 2 * (1 + x) ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_two, div_le_iff₀ (by positivity),
      show 2 * ((1 + x) ^ 2)⁻¹ * (1 + x ^ 2) = 2 * (1 + x ^ 2) / (1 + x) ^ 2 by ring, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (x - 1)]
  calc Real.log (2 + x) / (1 + x ^ 2) = Real.log (2 + x) * (1 / (1 + x ^ 2)) := by ring
    _ ≤ (3 * (1 + x) ^ (1 / 2 : ℝ)) * (2 * (1 + x) ^ (-2 : ℝ)) := mul_le_mul hlog hsq (by positivity) (by positivity)
    _ = 6 * (1 + x) ^ (-(3 / 2 : ℝ)) := by
        rw [show (3 * (1 + x) ^ (1 / 2 : ℝ)) * (2 * (1 + x) ^ (-2 : ℝ)) = 6 * ((1 + x) ^ (1 / 2 : ℝ) * (1 + x) ^ (-2 : ℝ)) by ring,
          ← Real.rpow_add (by linarith)]; norm_num

/-- uniform decay of H = paperFT k near the real axis: for |Im z| ≤ 1,
‖paperFT k z‖ ≤ 2 e^{Lam} (‖k‖₁ + ‖k″‖₁)/(1 + (Re z)²). -/
lemma norm_paperFT_le_uniform {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hki : Integrable k) {Lam : ℝ}
    (hLam : 0 ≤ Lam) (hsupp : ∀ u, k u ≠ 0 → |u| ≤ Lam) {z : ℂ} (hz : |z.im| ≤ 1) :
    ‖paperFT k z‖ ≤ 2 * Real.exp Lam * ((∫ u, ‖k u‖) + ∫ u, ‖deriv (deriv k) u‖) / (1 + z.re ^ 2) := by
  set N₀ := ∫ u, ‖k u‖; set N₂ := ∫ u, ‖deriv (deriv k) u‖
  have hN₀0 : 0 ≤ N₀ := integral_nonneg fun _ => norm_nonneg _
  have hN₂0 : 0 ≤ N₂ := integral_nonneg fun _ => norm_nonneg _
  have he : Real.exp (|z.im| * Lam) ≤ Real.exp Lam := Real.exp_le_exp.mpr (by nlinarith [abs_nonneg z.im])
  by_cases hre : z.re ^ 2 ≤ 1
  · refine (norm_paperFT_le hki hsupp z).trans ((mul_le_mul_of_nonneg_right he hN₀0).trans ?_)
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg (Real.exp_pos Lam).le hN₂0, mul_nonneg (Real.exp_pos Lam).le hN₀0]
  · push Not at hre
    have hzn : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith [sq_nonneg z.im]
    calc ‖paperFT k z‖ ≤ Real.exp (|z.im| * Lam) * N₂ / ‖z‖ ^ 2 :=
          norm_paperFT_le_div hk hsupp (fun h => by rw [h] at hre; simp at hre; linarith)
      _ ≤ Real.exp Lam * N₂ / z.re ^ 2 := by gcongr
      _ ≤ 2 * Real.exp Lam * (N₀ + N₂) / (1 + z.re ^ 2) := by
          rw [div_le_div_iff₀ (by linarith) (by positivity)]
          nlinarith [mul_nonneg (Real.exp_pos Lam).le hN₂0, mul_nonneg (Real.exp_pos Lam).le hN₀0]

/-- growth of logDeriv Γℝ on 1/2 ≤ Re s ≤ 3/2. -/
lemma norm_logDeriv_Gammaℝ_le : ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 2 →
    ‖logDeriv Complex.Gammaℝ (σ + t * I)‖ ≤ C * Real.log (2 + |t|) := by
  obtain ⟨C, hC, hψ⟩ := digamma_growth_strip
  have hlogπ : 0 < Real.log Real.pi := Real.log_pos (by linarith [Real.pi_gt_three])
  refine ⟨2 * Real.log Real.pi + C, by positivity, fun σ t h1 h2 => ?_⟩
  rw [logDeriv_Gammaℝ (by simp; linarith)]
  have hs2 : ((σ : ℂ) + t * I) / 2 = ((σ / 2 : ℝ) : ℂ) + ((t / 2 : ℝ) : ℂ) * I := by push_cast; ring
  have hψb := hψ (((σ : ℂ) + t * I) / 2) (by rw [hs2]; simp; linarith) (by rw [hs2]; simp; linarith)
  rw [show (((σ : ℂ) + t * I) / 2).im = t / 2 by rw [hs2]; simp] at hψb
  have hlog2 : Real.log 2 ≤ Real.log (2 + |t|) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  have hloght : Real.log (2 + |t / 2|) ≤ Real.log (2 + |t|) :=
    Real.log_le_log (by positivity) (by rw [abs_div, abs_two]; linarith [abs_nonneg t])
  calc ‖-((Real.log Real.pi : ℝ) : ℂ) / 2 + 1 / 2 * Complex.digamma (((σ : ℂ) + t * I) / 2)‖
      ≤ ‖-((Real.log Real.pi : ℝ) : ℂ) / 2‖ + ‖1 / 2 * Complex.digamma (((σ : ℂ) + t * I) / 2)‖ := norm_add_le _ _
    _ = Real.log Real.pi / 2 + (1 / 2) * ‖Complex.digamma (((σ : ℂ) + t * I) / 2)‖ := by
        rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlogπ, norm_mul]; norm_num
    _ ≤ Real.log Real.pi / 2 + (1 / 2) * (C * Real.log (2 + |t / 2|)) := by gcongr
    _ ≤ (2 * Real.log Real.pi + C) * Real.log (2 + |t|) := by
        nlinarith [hC.le, Real.log_two_gt_d9, Real.log_nonneg (show (1:ℝ) ≤ 2 + |t/2| by linarith [abs_nonneg (t/2)])]

/-- `H = Hfn k` is entire (paperFT of a compactly supported C² function). -/
theorem differentiable_Hfn {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    Differentiable ℂ (Hfn k) :=
  (differentiable_paperFT hk.continuous hkc).comp ((differentiable_id.sub_const _).div_const I)

/-- **G-generic archimedean line shift**: shifts `(H(c+it) + H(1−c−it))·G(c+it)` from `Re s = c`
to the critical line `Re s = 1/2` for any `G` holomorphic on `Re s > 0` with
`‖G(σ+it)‖ ≤ C_G log(2+|t|)` on `1/2 ≤ σ ≤ 3/2`. -/
theorem line_shift_generic {G : ℂ → ℂ} (hGd : ∀ s : ℂ, 0 < s.re → DifferentiableAt ℂ G s)
    (hGgrowth : ∃ C : ℝ, 0 < C ∧ ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ 3 / 2 →
      ‖G (σ + t * I)‖ ≤ C * Real.log (2 + |t|))
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3/2) :
    ∫ t : ℝ, (Hfn k (c + t * I) + Hfn k (1 - c - t * I)) * G (c + t * I)
      = ∫ t : ℝ, paperFT k t * (G (1/2 + t * I) + G (1/2 - t * I)) := by
  have hHd := differentiable_Hfn hk hkc
  set f₁ : ℂ → ℂ := fun s => Hfn k s * G s with hf₁
  set f₂ : ℂ → ℂ := fun s => Hfn k (1 - s) * G s with hf₂
  obtain ⟨Lam₁, hLam₁⟩ := Zeta23.EF.exists_abs_le_of_hasCompactSupport hkc
  set Lam : ℝ := max Lam₁ 0
  set N : ℝ := (∫ u, ‖k u‖) + ∫ u, ‖deriv (deriv k) u‖
  have hN0 : 0 ≤ N := add_nonneg (integral_nonneg fun _ => norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _)
  obtain ⟨CG, hCG, hGb⟩ := hGgrowth
  set M : ℝ := 2 * Real.exp Lam * N * CG * 6
  set φ : ℝ → ℝ := fun t => M * (1 + ‖t‖) ^ (-(3 / 2 : ℝ))
  have hφi : Integrable φ :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3/2) (by rw [Module.finrank_self]; norm_num)).const_mul M
  have hφlim : Filter.Tendsto (fun x : ℝ => M * (1 + x) ^ (-(3 / 2 : ℝ))) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num)).comp
      (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id)).const_mul M
  have hφtop : Filter.Tendsto φ Filter.atTop (nhds 0) :=
    hφlim.comp (Filter.tendsto_abs_atTop_atTop.congr fun x => (Real.norm_eq_abs x).symm)
  have hφbot : Filter.Tendsto φ Filter.atBot (nhds 0) :=
    hφlim.comp (Filter.tendsto_abs_atBot_atTop.congr fun x => (Real.norm_eq_abs x).symm)
  have hkey : ∀ (σ t : ℝ) (z : ℂ), 1 / 2 ≤ σ → σ ≤ c → |z.im| ≤ 1 → z.re ^ 2 = t ^ 2 →
      ‖paperFT k z‖ * ‖G (σ + t * I)‖ ≤ φ t := fun σ t z h1 h2 hz hzt => by
    have hH := norm_paperFT_le_uniform hk (hk.continuous.integrable_of_hasCompactSupport hkc)
      (le_max_right _ _) (fun u hu => (hLam₁ u hu).trans (le_max_left _ _)) hz
    rw [hzt] at hH
    calc ‖paperFT k z‖ * ‖G (σ + t * I)‖
        ≤ (2 * Real.exp Lam * N / (1 + t ^ 2)) * (CG * Real.log (2 + |t|)) :=
          mul_le_mul hH (hGb σ t h1 (by linarith)) (norm_nonneg _) (by positivity)
      _ = (2 * Real.exp Lam * N * CG) * (Real.log (2 + |t|) / (1 + |t| ^ 2)) := by rw [sq_abs]; ring
      _ ≤ (2 * Real.exp Lam * N * CG) * (6 * (1 + |t|) ^ (-(3 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left (log_two_add_div_le (abs_nonneg t)) (by positivity)
      _ = φ t := by simp only [φ, M, Real.norm_eq_abs]; ring
  have hb₁ : ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ c → ‖f₁ (σ + t * I)‖ ≤ φ t := fun σ t h1 h2 => by
    simp only [hf₁, Hfn, norm_mul]
    rw [show ((σ : ℂ) + t * I - 1 / 2) / I = (t : ℂ) + ((1 / 2 - σ : ℝ) : ℂ) * I by field_simp; push_cast; ring_nf; simp [I_sq]; ring]
    exact hkey σ t _ h1 h2 (by simp; rw [abs_le]; constructor <;> linarith) (by simp)
  have hb₂ : ∀ σ t : ℝ, 1 / 2 ≤ σ → σ ≤ c → ‖f₂ (σ + t * I)‖ ≤ φ t := fun σ t h1 h2 => by
    simp only [hf₂, Hfn, norm_mul]
    rw [show ((1 - ((σ : ℂ) + t * I)) - 1 / 2) / I = ((-t : ℝ) : ℂ) + ((σ - 1 / 2 : ℝ) : ℂ) * I by field_simp; push_cast; ring_nf; simp [I_sq]; ring]
    exact hkey σ t _ h1 h2 (by simp; rw [abs_le]; constructor <;> linarith) (by simp)
  have hf₁d : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → DifferentiableAt ℂ f₁ s := fun s h1 _ => (hHd s).mul (hGd s (by linarith))
  have hf₂d : ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ c → DifferentiableAt ℂ f₂ s := fun s h1 _ =>
    ((hHd (1 - s)).comp s ((differentiableAt_const _).sub differentiableAt_id)).mul (hGd s (by linarith))
  have hab : (1:ℝ) / 2 ≤ c := by linarith
  have hi : ∀ σ : ℝ, 1 / 2 ≤ σ → σ ≤ c →
      Integrable (fun t : ℝ => f₁ (σ + t * I)) ∧ Integrable (fun t : ℝ => f₂ (σ + t * I)) := fun σ h1 h2 =>
    ⟨integrable_line (fun t => hf₁d _ (by simpa using h1) (by simp [h2])) hφi (fun t => hb₁ σ t h1 h2),
     integrable_line (fun t => hf₂d _ (by simpa using h1) (by simp [h2])) hφi (fun t => hb₂ σ t h1 h2)⟩
  rw [show ∫ t : ℝ, (Hfn k (c + t * I) + Hfn k (1 - c - t * I)) * G (c + t * I)
        = (∫ t : ℝ, f₁ (c + t * I)) + ∫ t : ℝ, f₂ (c + t * I) by
      rw [← integral_add (hi c hab le_rfl).1 (hi c hab le_rfl).2]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t => by
        simp only [hf₁, hf₂, show (1 : ℂ) - (↑c + ↑t * I) = 1 - ↑c - ↑t * I by ring]; ring),
    vertical_line_shift hab hf₁d hφi hb₁ hφtop hφbot, vertical_line_shift hab hf₂d hφi hb₂ hφtop hφbot]
  have e₁ : ∀ t : ℝ, f₁ ((1/2 : ℝ) + t * I) = paperFT k t * G (1/2 + t * I) := fun t => by
    simp only [hf₁, Hfn]; congr 2 <;> (push_cast; try field_simp; try ring)
  have e₂ : ∀ t : ℝ, f₂ ((1/2 : ℝ) + t * I) = paperFT k (((-t : ℝ) : ℂ)) * G (1/2 + t * I) := fun t => by
    simp only [hf₂, Hfn]; congr 2 <;> (push_cast; try field_simp; try ring)
  simp_rw [e₁, e₂]
  rw [show ∫ t : ℝ, paperFT k (((-t : ℝ) : ℂ)) * G (1/2 + t * I) = ∫ t : ℝ, paperFT k t * G (1/2 - t * I) by
      rw [← integral_neg_eq_self]
      exact integral_congr_ae (Filter.Eventually.of_forall fun t => by simp only [neg_neg]; push_cast; ring_nf),
    ← integral_add (by simpa only [e₁] using (hi (1/2) le_rfl hab).1)
      (((hi (1/2) le_rfl hab).2.congr (Filter.Eventually.of_forall e₂)).comp_neg.congr
        (Filter.Eventually.of_forall fun t => by simp only [neg_neg]; push_cast; ring_nf))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)

/-- **Archimedean line shift**: the Γℝ'/Γℝ-part of the two
vertical lines shifts to the critical line (instantiation of `line_shift_generic`). -/
theorem gamma_line_shift {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3/2) :
    ∫ t : ℝ, (Hfn k (c + t * I) + Hfn k (1 - c - t * I)) * logDeriv Complex.Gammaℝ (c + t * I)
      = ∫ t : ℝ, paperFT k t
        * (logDeriv Complex.Gammaℝ (1/2 + t * I) + logDeriv Complex.Gammaℝ (1/2 - t * I)) :=
  line_shift_generic
    (fun s hs => by
      have hA := analyticAt_Gammaℝ hs
      rw [show logDeriv Complex.Gammaℝ = fun z => deriv Gammaℝ z / Gammaℝ z from funext (logDeriv_apply _)]
      exact hA.deriv.differentiableAt.div hA.differentiableAt (Gammaℝ_ne_zero_of_re_pos hs))
    norm_logDeriv_Gammaℝ_le hk hkc hc1 hc2

end WeilEF
end Zeta23
