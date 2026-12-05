/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Zeta23.ThmE.EFLitChi
import Zeta23.WeilEF.Main
import Zeta23.ThmE.FullLineChiAssembly

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory Real Set DirichletCharacter
open scoped BigOperators ArithmeticFunction

namespace Zeta23
namespace ThmE

open Zeta23.WeilEF

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Inverse-character values are the conjugates: `(χ⁻¹)(n) = conj (χ(n))`. -/
theorem inv_coeff_eq_conj (a : ZMod q) : (χ⁻¹ a : ℂ) = (starRingEnd ℂ) (χ a) := by
  by_cases ha : IsUnit a
  · rw [MulChar.inv_apply_eq_inv' χ a, Complex.inv_eq_conj]
    exact χ.unit_norm_eq_one ha.unit
  · rw [MulChar.map_nonunit χ ha, MulChar.map_nonunit χ⁻¹ ha, map_zero]

private theorem full_line_split_chi (hq : 1 < q) (hprim : χ.IsPrimitive)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    (∫ t : ℝ,
        (Hfn k (((5/4:ℝ):ℂ) + t * I) * logDeriv (completedLSym χ) (((5/4:ℝ):ℂ) + t * I)
          + Hfn k (1 - (5/4:ℝ) - t * I)
            * logDeriv (completedLSym χ⁻¹) (((5/4:ℝ):ℂ) + t * I)))
      = (∫ t : ℝ, (Hfn k (((5/4:ℝ):ℂ) + t * I) + Hfn k (1 - (5/4:ℝ) - t * I))
          * (logDeriv (completedLSym χ) (((5/4:ℝ):ℂ) + t * I)
            - logDeriv χ.LFunction (((5/4:ℝ):ℂ) + t * I)))
        + ((∫ t : ℝ, Hfn k (((5/4:ℝ):ℂ) + t * I)
              * logDeriv χ.LFunction (((5/4:ℝ):ℂ) + t * I))
          + ∫ t : ℝ, Hfn k (1 - (5/4:ℝ) - t * I)
              * logDeriv (χ⁻¹).LFunction (((5/4:ℝ):ℂ) + t * I)) := by
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq hprim
  have hχi1 : χ⁻¹ ≠ 1 := inv_ne_one hχ1
  have h54a : (1:ℝ) < 5/4 := by norm_num
  have h54b : (5/4:ℝ) ≤ 3/2 := by norm_num
  have hkneg2 : ContDiff ℝ 2 (fun u : ℝ => k (-u)) := hk.comp contDiff_neg
  have hknegc : HasCompactSupport (fun u : ℝ => k (-u)) := hkc.comp_homeomorph (Homeomorph.neg ℝ)
  have hH2eq : ∀ t : ℝ, Hfn k (1 - (5/4:ℝ) - t * I)
      = Hfn (fun u => k (-u)) (((5/4:ℝ):ℂ) + t * I) := fun t => Hfn_mirror k (5/4) t
  have harchdiff : ∀ t : ℝ,
      logDeriv (completedLSym χ⁻¹) (((5/4:ℝ):ℂ) + t * I)
          - logDeriv (χ⁻¹).LFunction (((5/4:ℝ):ℂ) + t * I)
        = logDeriv (completedLSym χ) (((5/4:ℝ):ℂ) + t * I)
          - logDeriv χ.LFunction (((5/4:ℝ):ℂ) + t * I) := fun t =>
    logDeriv_completedLSym_sub_L_inv hq hχ1 hχi1 (by simp)
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ1) (by simp; norm_num))
      (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ⁻¹ (Or.inl hχi1) (by simp; norm_num))
  have hintΓ := integrable_Hsum_mul_archDiff hq hχ1 hk hkc h54a h54b
  have hint1 := integrable_Hfn_mul_logDeriv_L hχ1 hk hkc h54a h54b
  have hint2 : Integrable (fun t : ℝ => Hfn k (1 - (5/4:ℝ) - t * I)
      * logDeriv (χ⁻¹).LFunction (((5/4:ℝ):ℂ) + t * I)) := by
    simpa only [hH2eq] using integrable_Hfn_mul_logDeriv_L hχi1 hkneg2 hknegc h54a h54b
  have hint12 : Integrable (fun t : ℝ => Hfn k (((5/4:ℝ):ℂ) + t * I)
      * logDeriv χ.LFunction (((5/4:ℝ):ℂ) + t * I)
      + Hfn k (1 - (5/4:ℝ) - t * I) * logDeriv (χ⁻¹).LFunction (((5/4:ℝ):ℂ) + t * I)) :=
    hint1.add hint2
  rw [← integral_add hint1 hint2, ← integral_add hintΓ hint12]
  congr 1; funext t
  linear_combination (Hfn k (1 - (5/4:ℝ) - t * I)) * (harchdiff t)

private theorem prime_legs_chi (hq : 1 < q) (hprim : χ.IsPrimitive)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    (1 / (2 * Real.pi) : ℂ) * ((∫ t : ℝ, Hfn k (((5/4:ℝ):ℂ) + t * I)
          * logDeriv χ.LFunction (((5/4:ℝ):ℂ) + t * I))
        + ∫ t : ℝ, Hfn k (1 - (5/4:ℝ) - t * I)
          * logDeriv (χ⁻¹).LFunction (((5/4:ℝ):ℂ) + t * I))
      = - ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ)
          * ((coeff χ) n * k (Real.log n) + (starRingEnd ℂ) ((coeff χ) n) * k (-Real.log n)) := by
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq hprim
  have hχi1 : χ⁻¹ ≠ 1 := inv_ne_one hχ1
  have h54a : (1:ℝ) < 5/4 := by norm_num
  have hkneg2 : ContDiff ℝ 2 (fun u : ℝ => k (-u)) := hk.comp contDiff_neg
  have hknegc : HasCompactSupport (fun u : ℝ => k (-u)) := hkc.comp_homeomorph (Homeomorph.neg ℝ)
  have hH2eq : ∀ t : ℝ, Hfn k (1 - (5/4:ℝ) - t * I)
      = Hfn (fun u => k (-u)) (((5/4:ℝ):ℂ) + t * I) := fun t => Hfn_mirror k (5/4) t
  have hζ1 : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hfn k (((5/4:ℝ):ℂ) + t * I)
      * logDeriv χ.LFunction (((5/4:ℝ):ℂ) + t * I)
      = -∑' n : ℕ, (coeff χ) n * ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (Real.log n) :=
    prime_leg_of_neg (prime_side_line_chi hχ1 hk hkc h54a)
  have hζ2 : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hfn k (1 - (5/4:ℝ) - t * I)
      * logDeriv (χ⁻¹).LFunction (((5/4:ℝ):ℂ) + t * I)
      = -∑' n : ℕ, (starRingEnd ℂ) ((coeff χ) n) * ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (-Real.log n) := by
    have h := prime_leg_of_neg (prime_side_line_chi hχi1 (k := fun u => k (-u)) hkneg2 hknegc h54a)
    have h3 : (∑' n : ℕ, ((χ⁻¹) n : ℂ) * ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (-Real.log n))
        = ∑' n : ℕ, (starRingEnd ℂ) ((coeff χ) n) * ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (-Real.log n) :=
      tsum_congr fun n => by rw [inv_coeff_eq_conj]; rfl
    rw [h3] at h
    simpa only [hH2eq] using h
  have hsum1 := summable_vonMangoldt_mul_compact (coeff χ) hkc
  have hsum2 := summable_vonMangoldt_mul_compact (fun n => (starRingEnd ℂ) ((coeff χ) n)) hknegc
  have hmerge : (∑' n : ℕ, (coeff χ) n * ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (Real.log n))
      + (∑' n : ℕ, (starRingEnd ℂ) ((coeff χ) n) * ((Λ n / Real.sqrt n : ℝ) : ℂ) * k (-Real.log n))
      = ∑' n : ℕ, ((Λ n / Real.sqrt n : ℝ) : ℂ)
        * ((coeff χ) n * k (Real.log n) + (starRingEnd ℂ) ((coeff χ) n) * k (-Real.log n)) := by
    rw [← hsum1.tsum_add hsum2]; exact tsum_congr fun n => by ring
  rw [mul_add, hζ1, hζ2, ← hmerge]; ring

/-- **The explicit formula for L(s,χ), literature form, discharged** — mirror of
`Zeta23.WeilEF.EF_lit_zeta`. -/
theorem EF_lit_chi_L (hq : 1 < q) (hprim : χ.IsPrimitive) :
    EF_lit_chi (parity χ) q (coeff χ) (LZeros (LSeam_of hq hprim)) := by
  intro k hk hkc
  refine ⟨EF_zero_sum_summable_chi hq hprim hk hkc, ?_⟩
  have hfull := full_line_identity_chi' hq hprim hk hkc (c := 5/4) (by norm_num) (by norm_num)
  have hΓeval : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
      (Hfn k (((5/4:ℝ):ℂ) + t * I) + Hfn k (1 - (5/4:ℝ) - t * I))
        * (logDeriv (completedLSym χ) (((5/4:ℝ):ℂ) + t * I)
          - logDeriv χ.LFunction (((5/4:ℝ):ℂ) + t * I))
      = (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r
          * ((((Complex.digamma (1 / 4 + ((parity χ : ℕ) : ℂ) / 2 + I * r / 2)).re
            + Real.log ((q:ℝ) / Real.pi) : ℝ)) : ℂ) := by
    congr 1
    rw [gamma_line_shift_chi' hq hprim hk hkc (by norm_num) (by norm_num)]
    congr 1; funext t; congr 1
    have hπ : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    have hreal : (2 * Real.pi * muq (parity χ) q t : ℝ)
        = (Complex.digamma (1 / 4 + ((parity χ : ℕ) : ℂ) / 2 + I * t / 2)).re
          + Real.log ((q:ℝ) / Real.pi) := by simp only [muq]; field_simp; ring
    rw [hreal]
  unfold literatureRHSchi
  calc ∑' ρ : (LZeros (LSeam_of hq hprim)).carrier,
        ((LZeros (LSeam_of hq hprim)).mult ρ : ℂ) * paperFT k (gammaOf (ρ:ℂ))
      = (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          (Hfn k (((5/4:ℝ):ℂ) + t * I) * logDeriv (completedLSym χ) (((5/4:ℝ):ℂ) + t * I)
            + Hfn k (1 - (5/4:ℝ) - t * I)
              * logDeriv (completedLSym χ⁻¹) (((5/4:ℝ):ℂ) + t * I)) := hfull.symm
    _ = _ := by
        rw [full_line_split_chi hq hprim hk hkc, mul_add, hΓeval, prime_legs_chi hq hprim hk hkc]
        ring

end ThmE
end Zeta23
