/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/EFLitChi.lean — the literature-form explicit formula for L(s,χ)
(primitive χ mod q > 1) and its bridge to ExplicitFormulaPaperChi, delegating
shared twisted inversion, Stirling-growth, and bridge machinery to
`Zeta23.ExplicitFormula` and `Zeta23.ExplicitFormula.Bridge`.
-/
import Zeta23.ThmE.PrimeSideChi
import Zeta23.ExplicitFormula.Bridge

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory Real Set Complex
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace ThmE

open Zeta23.PrimeSide

/-- Right-hand side of the literature explicit formula for L(s,χ), primitive χ mod q > 1
(no pole terms): `literatureRHS_of κ q c false k` without the `0 -` prefix. -/
def literatureRHSchi (κ q : ℕ) (c : ℕ → ℂ) (k : ℝ → ℂ) : ℂ :=
  - ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (c n * k (Real.log n) + (starRingEnd ℂ) (c n) * k (-Real.log n))
  + (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r
      * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re + Real.log (q / π) : ℝ)) : ℂ)

theorem literatureRHSchi_eq_of (κ q : ℕ) (c : ℕ → ℂ) (k : ℝ → ℂ) :
    literatureRHSchi κ q c k = Zeta23.EF.literatureRHS_of κ q c false k := by
  simp [literatureRHSchi, Zeta23.EF.literatureRHS_of]

/-- **H-EF(χ), literature form**: `EF_lit_of (literatureRHSchi κ q c) Z`. -/
def EF_lit_chi (κ q : ℕ) (c : ℕ → ℂ) (Z : ZeroConfig) : Prop :=
  Zeta23.EF.EF_lit_of (literatureRHSchi κ q c) Z

theorem integrable_paperFT_mul_sin {k : ℝ → ℂ}
    (hFk : Integrable (FourierTransform.fourier k)) (y : ℝ) :
    Integrable (fun r : ℝ => paperFT k r * (Real.sin (r * y) : ℂ)) :=
  Zeta23.EF.integrable_paperFT_mul_sin hFk y

theorem ck_add_conj_k_neg {k : ℝ → ℂ} (hk : Continuous k) (hki : Integrable k)
    (hFk : Integrable (FourierTransform.fourier k)) (cc : ℂ) (y : ℝ) :
    cc * k y + (starRingEnd ℂ) cc * k (-y)
      = (1 / π : ℂ) * ∫ τ : ℝ, paperFT k τ
          * ((cc.re * Real.cos (τ * y) + cc.im * Real.sin (τ * y) : ℝ) : ℂ) :=
  Zeta23.EF.ck_add_conj_k_neg hk hki hFk cc y

theorem prime_summand_chi_eq_zero {c : ℕ → ℂ} {k : ℝ → ℂ} {L : ℝ}
    (hks : tsupport k ⊆ Icc (-L) L) {n : ℕ} (hn : n ∉ Finset.Ioc 0 ⌊Real.exp L⌋₊) :
    ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
      * (c n * k (Real.log n) + (starRingEnd ℂ) (c n) * k (-Real.log n)) = 0 :=
  Zeta23.EF.prime_summand_twisted_eq_zero hks hn

private theorem integrable_paperFT_mul_cos_sin {k : ℝ → ℂ}
    (hFk : Integrable (FourierTransform.fourier k)) (c : ℕ → ℂ) (n : ℕ) :
    Integrable (fun τ : ℝ => paperFT k τ
      * (((c n).re * Real.cos (τ * Real.log n) + (c n).im * Real.sin (τ * Real.log n) : ℝ) : ℂ)) := by
  have h1 := (Zeta23.EF.integrable_paperFT_mul_cos hFk (Real.log n)).const_mul (((c n).re : ℂ))
  have h2 := (integrable_paperFT_mul_sin hFk (Real.log n)).const_mul (((c n).im : ℂ))
  exact (h1.add h2).congr (Filter.Eventually.of_forall fun τ => by
    simp only [Pi.add_apply]; push_cast [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring)

private theorem paperFT_mul_PXc_eq (c : ℕ → ℂ) (k : ℝ → ℂ) (L : ℝ) :
    (fun τ : ℝ => paperFT k τ * (PXc c (Real.exp L) τ : ℂ))
      = fun τ : ℝ => ∑ n ∈ Finset.Ioc 0 ⌊Real.exp L⌋₊,
          (-(1 / π) * ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ))
          * (paperFT k τ * (((c n).re * Real.cos (τ * Real.log n)
            + (c n).im * Real.sin (τ * Real.log n) : ℝ) : ℂ)) := by
  ext τ
  rw [PXc_eq_sum_cos_sin]; push_cast; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).1
  rw [show ((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) = 1 / Real.sqrt n by
    rw [Real.rpow_neg hn0'.le, Real.sqrt_eq_rpow, ← one_div]]
  push_cast; ring

theorem integrable_paperFT_mul_PXc {k : ℝ → ℂ} (c : ℕ → ℂ) (L : ℝ)
    (hFk : Integrable (FourierTransform.fourier k)) :
    Integrable (fun τ : ℝ => paperFT k τ * (PXc c (Real.exp L) τ : ℂ)) := by
  rw [paperFT_mul_PXc_eq]
  exact integrable_finsetSum _ fun n _ => (integrable_paperFT_mul_cos_sin hFk c n).const_mul _

theorem prime_term_chi {_q : ℕ} {c : ℕ → ℂ} {k : ℝ → ℂ} {L : ℝ} (hk : Continuous k)
    (hks : tsupport k ⊆ Icc (-L) L) (hFk : Integrable (FourierTransform.fourier k)) :
    -(∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (c n * k (Real.log n) + (starRingEnd ℂ) (c n) * k (-Real.log n)))
      = ∫ τ : ℝ, paperFT k τ * (PXc c (Real.exp L) τ : ℂ) := by
  have hki : Integrable k :=
    hk.integrable_of_hasCompactSupport (Zeta23.EF.hasCompactSupport_of_tsupport_subset hks)
  rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊Real.exp L⌋₊) (fun n hn => prime_summand_chi_eq_zero hks hn),
    paperFT_mul_PXc_eq, integral_finsetSum _ (fun n _ => (integrable_paperFT_mul_cos_sin hFk c n).const_mul _),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [ck_add_conj_k_neg hk hki hFk (c n) (Real.log n), Zeta23.EF.cintegral_const_mul]; ring

theorem gamma_term_chi {κ q : ℕ} (_hq : 1 ≤ q) (k : ℝ → ℂ) :
    (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r
        * ((((Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re + Real.log (q / π) : ℝ)) : ℂ)
      = ∫ τ : ℝ, paperFT k τ * (muq κ q τ : ℂ) := by
  rw [← Zeta23.EF.cintegral_const_mul]; congr 1; ext r; simp only [muq]; push_cast; ring

theorem literatureRHSchi_eq_integral_nu {κ q : ℕ} {c : ℕ → ℂ} {k : ℝ → ℂ} {L : ℝ}
    (hq : 1 ≤ q) (_hL : 0 < L) (hk : Continuous k)
    (hks : tsupport k ⊆ Icc (-L) L) (hFk : Integrable (FourierTransform.fourier k))
    (hμ : Integrable (fun τ : ℝ => paperFT k τ * (muq κ q τ : ℂ))) :
    literatureRHSchi κ q c k = ∫ τ : ℝ, paperFT k τ * (nuXc κ q c (Real.exp L) τ : ℂ) := by
  have hP := integrable_paperFT_mul_PXc (k := k) c L hFk
  unfold literatureRHSchi
  rw [prime_term_chi (_q := q) hk hks hFk, gamma_term_chi hq k, ← integral_add hP hμ]
  congr 1; ext τ; simp only [nuXc]; push_cast; ring

theorem abs_muq_le_of_gammaFactsChi {κ q : ℕ} (hΓq : GammaFactsChi κ q) (hq : 1 ≤ q) :
    ∃ K₂ : ℝ, 0 ≤ K₂ ∧ ∀ τ : ℝ, |muq κ q τ| ≤ K₂ * (1 + |τ|) ^ (1 / 2 : ℝ) :=
  Zeta23.EF.abs_le_of_stirling (by exact_mod_cast hq) hΓq.smooth.continuous hΓq.stirling

theorem integrable_paperFT_mul_muq {κ q : ℕ} {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) (hΓq : GammaFactsChi κ q) (hq : 1 ≤ q) :
    Integrable (fun τ : ℝ => paperFT k τ * (muq κ q τ : ℂ)) :=
  Zeta23.EF.integrable_paperFT_mul_of_sqrt_growth hk hkc hΓq.smooth.continuous
    (abs_muq_le_of_gammaFactsChi hΓq hq)

/-- **Bridge** (App-A-for-χ): delegates to `Zeta23.EF.prop_EF_of_lit_gen`. -/
theorem explicitFormulaPaperChi_of_lit {κ q : ℕ} {c : ℕ → ℂ} {Z : ZeroConfig}
    (hEF : EF_lit_chi κ q c Z) (hΓq : GammaFactsChi κ q) (hq : 1 ≤ q)
    (_hc : CoeffOK q c) :
    ExplicitFormulaPaperChi κ q c Z := by
  intro L hL f g hf hg hfs hgs
  have hfc : HasCompactSupport f := Zeta23.EF.hasCompactSupport_of_tsupport_subset hfs
  have hgc : HasCompactSupport g := Zeta23.EF.hasCompactSupport_of_tsupport_subset hgs
  have hkd := Zeta23.EF.weilTest_contDiff hf hg.continuous hfc
  have hkcs := Zeta23.EF.weilTest_hasCompactSupport hfc hgc
  have hFk := Zeta23.EF.integrable_fourier_of_contDiff_two hkd hkcs
  have hμ := integrable_paperFT_mul_muq hkd hkcs hΓq hq
  have hnuint : Integrable (fun τ : ℝ => paperFT (Zeta23.EF.weilTest f g) τ
      * (nuXc κ q c (Real.exp L) τ : ℂ)) :=
    (hμ.add (integrable_paperFT_mul_PXc c L hFk)).congr
      (Filter.Eventually.of_forall fun τ => by simp only [Pi.add_apply, nuXc]; push_cast; ring)
  exact Zeta23.EF.prop_EF_of_lit_gen Z (literatureRHSchi κ q c) (nuXc κ q c (Real.exp L))
    hEF hf hg hfs hgs hnuint
    (literatureRHSchi_eq_integral_nu hq hL hkd.continuous (Zeta23.EF.tsupport_weilTest_subset hfs hgs) hFk hμ)

end ThmE
end Zeta23
