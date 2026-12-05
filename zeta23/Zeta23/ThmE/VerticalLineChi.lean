/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/VerticalLineChi.lean.  The twisted prime side for L(s,χ):
(1/2π)∫ H(c+it)·(−L'/L)(c+it) dt = Σ_n Λ(n)χ(n)n^{−1/2} k(log n), by the same tilted-inversion
device as Zeta23/WeilEF/VerticalLine.lean (tilt/tilted_inversion/Hfn_line are k-generic, reused).
-/
import Zeta23.WeilEF.VerticalLine
import Zeta23.ThmE.LandauChi

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory Real Set
open scoped BigOperators ArithmeticFunction LSeries.notation

namespace Zeta23
namespace ThmE

open Zeta23.WeilEF

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- −L'/L = the twisted Dirichlet series on Re s > 1 (glue of Mathlib's
LSeries_twist_vonMangoldt_eq with the LFunction/LSeries identification). -/
theorem neg_logDeriv_LFunction_eq (_hχ1 : χ ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    -logDeriv χ.LFunction s = LSeries (fun n => (χ n : ℂ) * (Λ n : ℂ)) s := by
  have hds : deriv χ.LFunction s = deriv (LSeries (fun n => (χ n : ℂ))) s := by
    refine Filter.EventuallyEq.deriv_eq ?_
    refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨{z | 1 < z.re},
      (isOpen_lt continuous_const continuous_re).mem_nhds hs, fun z hz => ?_⟩
    exact DirichletCharacter.LFunction_eq_LSeries χ hz
  have h2 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
  rw [logDeriv, Pi.div_apply, hds, DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h3 : (fun n : ℕ => (χ n : ℂ) * (Λ n : ℂ)) = (↗χ * ↗Λ : ℕ → ℂ) := by
    funext n
    simp [Pi.mul_apply]
  rw [h3, h2]
  ring

/-- Pointwise on the line: the integrand as a twisted tsum. -/
theorem integrand_eq_tsum_chi (hχ1 : χ ≠ 1) {k : ℝ → ℂ} {c : ℝ} (hc1 : 1 < c) (t : ℝ) :
    Hfn k ((c:ℝ) + t * I) * (-logDeriv χ.LFunction (((c:ℝ):ℂ) + t * I))
      = ∑' n : ℕ, paperFT (tilt k (c - 1/2)) t
          * LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) (((c:ℝ):ℂ) + t * I) n := by
  have hre : 1 < ((((c:ℝ)):ℂ) + t * I).re := by
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    simpa using hc1
  rw [Hfn_line, neg_logDeriv_LFunction_eq hχ1 hre, LSeries, ← tsum_mul_left]

omit [NeZero q] in
/-- Per-n line integral, twisted: pulls `χ n` out of `per_n_line_integral`. -/
theorem per_n_line_integral_chi {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (n : ℕ) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
        paperFT (tilt k (c - 1/2)) t
          * LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) (((c:ℝ):ℂ) + t * I) n
      = (χ n : ℂ) * ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) := by
  have hterm : ∀ t : ℝ, paperFT (tilt k (c - 1/2)) t
        * LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) (((c:ℝ):ℂ) + t * I) n
      = (χ n : ℂ) * (paperFT (tilt k (c - 1/2)) t
        * LSeries.term (fun n => (Λ n : ℂ)) (((c:ℝ):ℂ) + t * I) n) := by
    intro t
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term_zero]
    · simp only [LSeries.term_of_ne_zero hn]; ring
  simp_rw [hterm]
  rw [Zeta23.EF.cintegral_const_mul,
    show (1 / (2 * (Real.pi : ℂ))) * ((χ n : ℂ) * ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t
          * LSeries.term (fun n => (Λ n : ℂ)) (((c:ℝ):ℂ) + t * I) n)
      = (χ n : ℂ) * ((1 / (2 * (Real.pi : ℂ))) * ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t
          * LSeries.term (fun n => (Λ n : ℂ)) (((c:ℝ):ℂ) + t * I) n) from by ring,
    per_n_line_integral hk hkc n, mul_assoc]

omit [NeZero q] in
/-- Twisted tsum/integral swap (delegates to `line_integral_swap_twist`). -/
theorem line_integral_swap_chi (_hχ1 : χ ≠ 1) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) :
    ∫ t : ℝ, (∑' n : ℕ, paperFT (tilt k (c - 1/2)) t
        * LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) (((c:ℝ):ℂ) + t * I) n)
      = ∑' n : ℕ, ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t
        * LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) (((c:ℝ):ℂ) + t * I) n :=
  line_integral_swap_twist (fun n => (χ n : ℂ))
    (fun n => DirichletCharacter.norm_le_one χ (n : ZMod q)) hk hkc hc1

/-- **The twisted prime side**: (1/2π)∫ H(c+it)(−L'/L)(c+it)dt = Σ Λ(n)χ(n)n^{−1/2}k(log n). -/
theorem prime_side_line_chi (hχ1 : χ ≠ 1) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hfn k ((c:ℝ) + t * I)
        * (-logDeriv χ.LFunction (((c:ℝ):ℂ) + t * I))
      = ∑' n : ℕ, (χ n : ℂ) * ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) := by
  have h1 : ∀ t : ℝ, Hfn k ((c:ℝ) + t * I) * (-logDeriv χ.LFunction (((c:ℝ):ℂ) + t * I))
      = ∑' n : ℕ, paperFT (tilt k (c - 1/2)) t
        * LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) (((c:ℝ):ℂ) + t * I) n :=
    fun t => integrand_eq_tsum_chi hχ1 hc1 t
  calc (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hfn k ((c:ℝ) + t * I)
        * (-logDeriv χ.LFunction (((c:ℝ):ℂ) + t * I))
      = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, ∑' n : ℕ, paperFT (tilt k (c - 1/2)) t
          * LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) (((c:ℝ):ℂ) + t * I) n := by
        rw [integral_congr_ae (Filter.Eventually.of_forall h1)]
    _ = (1 / (2 * Real.pi) : ℂ) * ∑' n : ℕ, ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t
          * LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) (((c:ℝ):ℂ) + t * I) n := by
        rw [line_integral_swap_chi hχ1 hk hkc hc1]
    _ = ∑' n : ℕ, (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, paperFT (tilt k (c - 1/2)) t
          * LSeries.term (fun n => (χ n : ℂ) * (Λ n : ℂ)) (((c:ℝ):ℂ) + t * I) n := by
        rw [← tsum_mul_left]
    _ = ∑' n : ℕ, (χ n : ℂ) * ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) :=
        tsum_congr fun n => per_n_line_integral_chi hk hkc n

end ThmE
end Zeta23
