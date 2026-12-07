/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/WeilEF/Main.lean — Final assembly: EF_lit for the concrete ζ zero configuration,
plus shared prime-sum finiteness and leg-negation helpers reused by `ThmE/MainChi.lean`.
-/
import Zeta23.WeilEF.FullLineAssembly

noncomputable section

namespace Zeta23
namespace WeilEF

open Complex MeasureTheory
open scoped ArithmeticFunction

/-- Mirror identity: the left-line test factor is the right-line factor of the reflected test
function: `H_k(1 − c − it) = H_{k∘neg}(c + it)`. -/
theorem Hfn_mirror (k : ℝ → ℂ) (c t : ℝ) :
    Hfn k (1 - c - t * I) = Hfn (fun u => k (-u)) ((c:ℂ) + t * I) := by
  rw [Hfn_line]
  unfold Hfn tilt paperFT
  conv_rhs => rw [← integral_neg_eq_self]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [neg_neg]
  have harg : I * ((1 - (c:ℂ) - t * I - 1/2) / I) * u
      = (((- ((c - 1/2) * u) : ℝ)) : ℂ) + I * ↑t * ↑(-u : ℝ) := by
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    field_simp; push_cast; ring
  rw [harg, Complex.exp_add, ← Complex.ofReal_exp]; push_cast; ring_nf

/-- Finite-support summability of `n ↦ cf n * (Λ n / √n) * g (log n)` for any compactly
supported `g : ℝ → ℂ` and arbitrary coefficients `cf : ℕ → ℂ`. -/
theorem summable_vonMangoldt_mul_compact (cf : ℕ → ℂ) {g : ℝ → ℂ} (hgc : HasCompactSupport g) :
    Summable (fun n : ℕ => cf n * ((Λ n / Real.sqrt n : ℝ) : ℂ) * g (Real.log n)) := by
  obtain ⟨B₁, hB₁⟩ := Zeta23.EF.exists_abs_le_of_hasCompactSupport hgc
  refine summable_of_hasFiniteSupport ((Set.finite_Iic ⌈Real.exp (max B₁ 0)⌉₊).subset fun n hn => ?_)
  rw [Function.mem_support] at hn
  have hgne : g (Real.log n) ≠ 0 := fun h => hn (by rw [h, mul_zero])
  have hn0 : n ≠ 0 := by rintro rfl; simp at hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0
  have hle : (n : ℝ) ≤ Real.exp (max B₁ 0) := by
    calc (n : ℝ) = Real.exp (Real.log n) := (Real.exp_log (by linarith)).symm
      _ ≤ Real.exp (max B₁ 0) :=
          Real.exp_le_exp.mpr ((le_abs_self _).trans ((hB₁ _ hgne).trans (le_max_left _ _)))
  exact Set.mem_Iic.mpr (by exact_mod_cast hle.trans (Nat.le_ceil _))

/-- Sign flip for a prime-side vertical line integral. -/
theorem prime_leg_of_neg {φ L : ℝ → ℂ} {S : ℂ}
    (h : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, φ t * (-L t) = S) :
    (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, φ t * L t = -S := by
  have h2 : (∫ t : ℝ, φ t * (-L t)) = -∫ t : ℝ, φ t * L t := by
    rw [← integral_neg]; congr 1; funext t; ring
  rw [h2] at h; linear_combination -h

/-- Integrability of the two-sided Γℝ vertical-line integrand on `Re s = c ∈ (1, 3/2]`. -/
theorem integrable_weight_mul_logDeriv_Gammaℝ {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    Integrable (fun t : ℝ => (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * logDeriv Complex.Gammaℝ ((c : ℂ) + t * I)) := by
  have hkneg2 : ContDiff ℝ 2 (fun u : ℝ => k (-u)) := hk.comp contDiff_neg
  have hknegc : HasCompactSupport (fun u : ℝ => k (-u)) := hkc.comp_homeomorph (Homeomorph.neg ℝ)
  have h1 := integrable_Hfn_mul_logDeriv_Gammaℝ hk hkc (σ := c) (by linarith) hc2
  have h2 : Integrable (fun t : ℝ => Hfn k (1 - c - t * I)
      * logDeriv Complex.Gammaℝ ((c : ℂ) + t * I)) := by
    simpa only [Hfn_mirror k c] using
      integrable_Hfn_mul_logDeriv_Gammaℝ hkneg2 hknegc (σ := c) (by linarith) hc2
  exact (h1.add h2).congr (Filter.Eventually.of_forall fun t => by simp only [Pi.add_apply]; ring)

/-- Evaluation of the two-sided Γℝ vertical-line integral on `Re s = c ∈ (1, 3/2]`. -/
theorem gamma_line_eval {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * logDeriv Complex.Gammaℝ ((c : ℂ) + t * I))
      = (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r * ((Zeta23.EF.gammaBracket r : ℝ) : ℂ) := by
  congr 1; rw [gamma_line_shift hk hkc hc1 hc2]
  congr 1; funext t; rw [gammaR_bracket t]
  congr 2; unfold Zeta23.EF.gammaBracket; congr 3; ring

/-- Shared explicit-formula assembly on any vertical line `Re s = c ∈ (1, 3/2]`:
`(1/2π) ∫ [H(c+it) + H(1−c−it)] · Λ'/Λ(c+it) dt + H(0) + H(1) = literatureRHS k`. -/
theorem completedZeta_line_eq_literatureRHS {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * logDeriv completedRiemannZeta ((c : ℂ) + t * I)) + Hfn k 0 + Hfn k 1
      = Zeta23.EF.literatureRHS k := by
  have hkneg2 : ContDiff ℝ 2 (fun u : ℝ => k (-u)) := hk.comp contDiff_neg
  have hknegc : HasCompactSupport (fun u : ℝ => k (-u)) := hkc.comp_homeomorph (Homeomorph.neg ℝ)
  have hint1 := integrable_Hfn_mul_logDeriv_zeta hk hkc hc1 hc2
  have hint2 : Integrable (fun t : ℝ => Hfn k (1 - c - t * I)
      * logDeriv riemannZeta ((c : ℂ) + t * I)) := by
    simpa only [Hfn_mirror k c] using integrable_Hfn_mul_logDeriv_zeta hkneg2 hknegc hc1 hc2
  have hintζ : Integrable (fun t : ℝ => (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
      * logDeriv riemannZeta ((c : ℂ) + t * I)) :=
    (hint1.add hint2).congr (Filter.Eventually.of_forall fun t => by simp only [Pi.add_apply]; ring)
  have hintΓ := integrable_weight_mul_logDeriv_Gammaℝ hk hkc hc1 hc2
  have hsplitint : (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * logDeriv completedRiemannZeta ((c : ℂ) + t * I))
      = (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
          * logDeriv Complex.Gammaℝ ((c : ℂ) + t * I))
        + ∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
          * logDeriv riemannZeta ((c : ℂ) + t * I) := by
    rw [← integral_add hintΓ hintζ]
    congr 1; funext t
    show (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
      * logDeriv completedRiemannZeta ((c : ℂ) + t * I) = _
    rw [logDeriv_completedZeta_line hc1 t]; ring
  have hζ1 : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hfn k ((c : ℂ) + t * I)
      * logDeriv riemannZeta ((c : ℂ) + t * I)
      = -∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) :=
    prime_leg_of_neg (prime_side_line hk hkc hc1)
  have hζ2 : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hfn k (1 - c - t * I)
      * logDeriv riemannZeta ((c : ℂ) + t * I)
      = -∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (-Real.log n) := by
    simpa only [Hfn_mirror k c] using prime_leg_of_neg (prime_side_line hkneg2 hknegc hc1)
  have hsum1 : Summable (fun n : ℕ => ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (Real.log n)) := by
    simpa using summable_vonMangoldt_mul_compact (fun _ => 1) hkc
  have hsum2 : Summable (fun n : ℕ => ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (-Real.log n)) := by
    simpa using summable_vonMangoldt_mul_compact (fun _ => 1) hknegc
  have hζboth : (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I)
      + Hfn k (1 - c - t * I)) * logDeriv riemannZeta ((c : ℂ) + t * I))
      = -∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ) * (k (Real.log n) + k (-Real.log n)) := by
    have hsum_int : (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * logDeriv riemannZeta ((c : ℂ) + t * I))
        = (∫ t : ℝ, Hfn k ((c : ℂ) + t * I) * logDeriv riemannZeta ((c : ℂ) + t * I))
          + ∫ t : ℝ, Hfn k (1 - c - t * I) * logDeriv riemannZeta ((c : ℂ) + t * I) := by
      rw [← integral_add hint1 hint2]; congr 1; funext t; ring
    rw [hsum_int, mul_add, hζ1, hζ2, ← neg_add, ← hsum1.tsum_add hsum2]
    congr 1; exact tsum_congr fun n => by ring
  have hpole0 : Hfn k 0 = paperFT k (I / 2) := by
    unfold Hfn; congr 1
    rw [div_eq_iff Complex.I_ne_zero, div_mul_eq_mul_div, Complex.I_mul_I]; norm_num
  have hpole1 : Hfn k 1 = paperFT k (-I / 2) := by
    unfold Hfn; congr 1
    rw [div_eq_iff Complex.I_ne_zero, show (-I / 2) * I = -(I * I) / 2 by ring, Complex.I_mul_I]; norm_num
  rw [Zeta23.EF.literatureRHS, hsplitint, mul_add, gamma_line_eval hk hkc hc1 hc2, hζboth, hpole0, hpole1]
  ring

/-- The literature-form Weil explicit formula holds for Mathlib's ζ. -/
theorem EF_lit_zeta (hs : ZetaSeam) : Zeta23.EF.EF_lit (zetaZeros hs) := by
  intro k hk hkc
  refine ⟨EF_zero_sum_summable hs hk hkc, ?_⟩
  have hfull := full_line_identity hs hk hkc (c := 5/4) (by norm_num) (by norm_num)
  have hrhs := completedZeta_line_eq_literatureRHS hk hkc (c := 5/4) (by norm_num) (by norm_num)
  calc ∑' ρ : (zetaZeros hs).carrier, ((zetaZeros hs).mult ρ : ℂ) * paperFT k (gammaOf (ρ:ℂ))
      = ∑' ρ : (zetaZeros hs).carrier, ((zetaZeros hs).mult ρ : ℂ) * Hfn k (ρ:ℂ) := rfl
    _ = (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k (((5/4:ℝ):ℂ) + t * I)
          + Hfn k (1 - (5/4:ℝ) - t * I)) * logDeriv completedRiemannZeta (((5/4:ℝ):ℂ) + t * I))
        + Hfn k 0 + Hfn k 1 := by rw [hfull]; ring
    _ = Zeta23.EF.literatureRHS k := hrhs

/-- **Hypothesis-free form**: `[eq:EFstd]` holds for the canonical unconditional ζ zero configuration. -/
theorem EF_lit_zetaZeroConfig : Zeta23.EF.EF_lit zetaZeroConfig := EF_lit_zeta zetaSeam

end WeilEF
end Zeta23
