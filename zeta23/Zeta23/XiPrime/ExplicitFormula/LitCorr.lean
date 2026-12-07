/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ExplicitFormula/LitCorr.lean — (EF2) archimedean line + the "literature form with correction" layer of the
ξ′ / W explicit formulas.

§A (archimedean, 1 < c ≤ 3/2):  (1/2π)∫[H(c+it)+H(1−c−it)]·L(c+it)dt = H(0)+H(1) + (1/2π)∫h·[Re ψ(¼+ir/2) − log π]
   (Γℝ piece: WeilEF.gamma_line_shift/gammaR_bracket; rational piece: FullLine.rational_line_inst).
§B (generic line Re s = c): HwC c k t := H(c+it)+H(1−c−it), its decay/continuity/integrability against bounded g, and
   the ζ-case evaluation  Efn_line_identity : (1/2π)∫ HwC·E = literatureRHS k  (E = L + ζ′/ζ; = the
   EF_lit_zeta right-hand side [eq:EFstd] at any 1 < c ≤ 3/2).
§C (ξ′ at c = 5/4): the input Props FullLineIdentity / RationalLine, dEE, Hw := HwC (5/4), Jcorr, and
   xiPrime_EF_lit_corr :  Σ'_{ρ₁} m_{ρ₁} h_k(γ_{ρ₁}) = literatureRHS k + Jcorr k  [ξ″/ξ′ = E + E′/E, Expansion].
-/
import Zeta23.XiPrime.ExplicitFormula.FullLine
import Zeta23.XiPrime.ExplicitFormula.DirichletLine

open scoped BigOperators ArithmeticFunction ComplexConjugate
open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace Zeta23
namespace XiPrime

open Zeta23.WeilEF (Hfn)

/-! ## §A. The archimedean line -/

/-- L splits as Γℝ′/Γℝ + (1/s + 1/(s−1)) (definition). -/
theorem Lfn_eq (s : ℂ) : Lfn s = logDeriv Complex.Gammaℝ s + (1 / s + 1 / (s - 1)) := by
  unfold Lfn; ring

/-- **Γℝ piece** (delegates to `WeilEF.gamma_line_eval`):
(1/2π)∫[H(c+it)+H(1−c−it)]·Γℝ′/Γℝ(c+it) dt = (1/2π)∫ h_k(r)·gammaBracket(r) dr. -/
theorem gamma_line {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * logDeriv Complex.Gammaℝ ((c : ℂ) + t * I))
      = (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r * ((Zeta23.EF.gammaBracket r : ℝ) : ℂ) :=
  Zeta23.WeilEF.gamma_line_eval hk hkc hc1 hc2

/-- **rational piece**: (1/2π)∫[H(c+it)+H(1−c−it)]·(1/(c+it) + 1/(c+it−1)) dt = H(0) + H(1)
— the f = s(s−1) instance (FullLine.rational_line_inst). -/
theorem rational_line {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    Integrable (fun t : ℝ => (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * (1 / ((c : ℂ) + t * I) + 1 / ((c : ℂ) + t * I - 1))) ∧
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * (1 / ((c : ℂ) + t * I) + 1 / ((c : ℂ) + t * I - 1)))
      = Hfn k 0 + Hfn k 1 :=
  rational_line_inst hk hkc hc1 hc2

/-- integrability of the Γℝ piece with the two-sided weight (delegates to `WeilEF`). -/
theorem integrable_weight_mul_logDeriv_Gammaℝ {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    Integrable (fun t : ℝ => (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * logDeriv Complex.Gammaℝ ((c : ℂ) + t * I)) :=
  Zeta23.WeilEF.integrable_weight_mul_logDeriv_Gammaℝ hk hkc hc1 hc2

/-- **(EF2)**: the archimedean line identity. -/
theorem archimedean_line {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3 / 2) :
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
        * Lfn ((c : ℂ) + t * I))
      = Hfn k 0 + Hfn k 1
        + (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, paperFT k r * ((Zeta23.EF.gammaBracket r : ℝ) : ℂ) := by
  obtain ⟨hRint, hR⟩ := rational_line hk hkc hc1 hc2
  rw [show (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)) * Lfn ((c : ℂ) + t * I))
      = (∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I)) * logDeriv Complex.Gammaℝ ((c : ℂ) + t * I))
        + ∫ t : ℝ, (Hfn k ((c : ℂ) + t * I) + Hfn k (1 - c - t * I))
          * (1 / ((c : ℂ) + t * I) + 1 / ((c : ℂ) + t * I - 1)) by
      rw [← integral_add (integrable_weight_mul_logDeriv_Gammaℝ hk hkc hc1 hc2) hRint]
      congr 1; funext t; rw [Lfn_eq]; ring,
    mul_add, gamma_line hk hkc hc1 hc2, hR]; ring

/-! ## §B. The generic line Re s = c: two-sided weight and the ζ-case evaluation -/

/-- the two-sided test weight on the line c: H(c+it) + H(1−c−it). -/
def HwC (c : ℝ) (k : ℝ → ℂ) (t : ℝ) : ℂ := Hfn k ((c:ℂ) + t * I) + Hfn k (1 - c - t * I)

theorem norm_HwC_le {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3/2) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, ‖HwC c k t‖ ≤ C / (1 + t ^ 2) :=
  norm_weight_le hk hkc (by linarith) (by linarith)

theorem continuous_HwC {c : ℝ} {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    Continuous (HwC c k) :=
  continuous_weight hk hkc c

theorem integrable_HwC_mul_bdd {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3/2) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {g : ℝ → ℂ} (hg : Continuous g) {M : ℝ} (hM : ∀ t, ‖g t‖ ≤ M) :
    Integrable (fun t : ℝ => HwC c k t * g t) := by
  obtain ⟨_, _, hC⟩ := norm_HwC_le hc1 hc2 hk hkc
  exact Zeta23.WeilEF.integrable_decay_mul_bdd (continuous_HwC hk hkc) hg hC hM

/-! ## the ζ evaluation at general c:  (1/2π)∫[H+H̃]·E = literatureRHS k -/

theorem Efn_line_identity {c : ℝ} (hc1 : 1 < c) (hc2 : c ≤ 3/2) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) :
    Integrable (fun t : ℝ => HwC c k t * Efn ((c:ℂ) + t * I)) ∧
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, HwC c k t * Efn ((c:ℂ) + t * I)) = Zeta23.EF.literatureRHS k := by
  have hintΛ : Integrable (fun t : ℝ => HwC c k t * logDeriv completedRiemannZeta ((c : ℂ) + t * I)) :=
    Zeta23.WeilEF.integrable_Fline hk hkc hc1 hc2
  obtain ⟨hintR, hR⟩ := rational_line hk hkc hc1 hc2
  have hEsplit : ∀ t : ℝ, HwC c k t * Efn ((c : ℂ) + t * I)
      = HwC c k t * logDeriv completedRiemannZeta ((c : ℂ) + t * I)
        + HwC c k t * (1 / ((c : ℂ) + t * I) + 1 / ((c : ℂ) + t * I - 1)) := fun t => by
    simp only [Efn, Lfn, Zeta23.WeilEF.logDeriv_completedZeta_line hc1 t]; ring
  refine ⟨(hintΛ.add hintR).congr (Eventually.of_forall fun t => (hEsplit t).symm), ?_⟩
  rw [show (∫ t : ℝ, HwC c k t * Efn ((c : ℂ) + t * I))
      = (∫ t : ℝ, HwC c k t * logDeriv completedRiemannZeta ((c : ℂ) + t * I))
        + ∫ t : ℝ, HwC c k t * (1 / ((c : ℂ) + t * I) + 1 / ((c : ℂ) + t * I - 1)) by
      dsimp only [HwC] at *; rw [← integral_add hintΛ hintR]; congr 1; funext t; exact hEsplit t,
    mul_add]
  simp only [HwC]; rw [hR, ← add_assoc]
  exact Zeta23.WeilEF.completedZeta_line_eq_literatureRHS hk hkc hc1 hc2

/-! ## §C. ξ′ at c = 5/4: input Props, the correction functional J, literature form with correction -/

/-! ## Input propositions (discharged elsewhere) -/

/-- (EF1) on the line c = 5/4, as a Prop (proved in `Main.full_line_identity`). -/
def FullLineIdentity : Prop :=
  ∀ (k : ℝ → ℂ), ContDiff ℝ 2 k → HasCompactSupport k →
    Summable (fun ρ : {ρ : ℂ | IsXiDerivZero ρ} => (xiDerivMult (ρ : ℂ) : ℂ) * Hfn k ρ) ∧
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k (((5/4:ℝ) : ℂ) + t * I) + Hfn k (1 - (5/4:ℝ) - t * I))
        * logDeriv xiDeriv (((5/4:ℝ) : ℂ) + t * I))
      = ∑' ρ : {ρ : ℂ | IsXiDerivZero ρ}, (xiDerivMult (ρ : ℂ) : ℂ) * Hfn k ρ

/-- the rational line identity at c = 5/4, as a Prop (Archimedean.rational_line). -/
def RationalLine : Prop :=
  ∀ (k : ℝ → ℂ), ContDiff ℝ 2 k → HasCompactSupport k →
    Integrable (fun t : ℝ => (Hfn k (((5/4:ℝ) : ℂ) + t * I) + Hfn k (1 - (5/4:ℝ) - t * I))
        * (1 / (((5/4:ℝ) : ℂ) + t * I) + 1 / (((5/4:ℝ) : ℂ) + t * I - 1))) ∧
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, (Hfn k (((5/4:ℝ) : ℂ) + t * I) + Hfn k (1 - (5/4:ℝ) - t * I))
        * (1 / (((5/4:ℝ) : ℂ) + t * I) + 1 / (((5/4:ℝ) : ℂ) + t * I - 1)))
      = Hfn k 0 + Hfn k 1

theorem rationalLine_holds : RationalLine := fun k hk hkc =>
  rational_line hk hkc (by norm_num) (by norm_num)

/-- E′/E on the line: the function g(t) := (deriv E / E)(5/4 + it). -/
def dEE (t : ℝ) : ℂ := deriv Efn (((5/4:ℝ) : ℂ) + t * I) / Efn (((5/4:ℝ) : ℂ) + t * I)

/-- the two-sided test weight on the line 5/4 (= HwC (5/4)). -/
def Hw (k : ℝ → ℂ) (t : ℝ) : ℂ := HwC (5/4) k t

/-- Jcorr k := (1/2π) ∫ [H(5/4+it) + H(1−5/4−it)]·(E′/E)(5/4+it) dt. -/
def Jcorr (k : ℝ → ℂ) : ℂ := (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, Hw k t * dEE t

/-- under (F2), Hw·(E′/E) is integrable. -/
theorem integrable_Hw_mul_dEE (hF2 : XiDerivZerosInStrip) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) : Integrable (fun t : ℝ => Hw k t * dEE t) := by
  obtain ⟨CE, hCE0, hCE⟩ := derivE_div_E_uniform hF2
  exact integrable_HwC_mul_bdd (by norm_num) (by norm_num) hk hkc
    (continuous_derivE_div_E_line (xiDeriv_ne_zero_line hF2)) hCE

/-- pointwise on Re s = 5/4:  ξ″/ξ′ = E + E′/E  (Expansion.logDeriv_xiDeriv_eq_Efn). -/
theorem logDeriv_xiDeriv_line_split' (hF2 : XiDerivZerosInStrip) (t : ℝ) :
    logDeriv xiDeriv (((5/4:ℝ) : ℂ) + t * I) = Efn (((5/4:ℝ) : ℂ) + t * I) + dEE t := by
  rw [logDeriv_xiDeriv_eq_Efn (one_lt_re_54 t) (xiDeriv_ne_zero_line hF2 t), dEE]

/-- **ξ′ explicit formula, literature form with correction**:
Σ' m_{ρ₁} h_k(γ_{ρ₁}) = literatureRHS k + Jcorr k. -/
theorem xiPrime_EF_lit_corr (hF2 : XiDerivZerosInStrip) (hEF1 : FullLineIdentity)
    (_hRL : RationalLine) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    Summable (fun ρ : {ρ : ℂ | IsXiDerivZero ρ} => (xiDerivMult (ρ : ℂ) : ℂ) * paperFT k (gammaOf ρ)) ∧
    ∑' ρ : {ρ : ℂ | IsXiDerivZero ρ}, (xiDerivMult (ρ : ℂ) : ℂ) * paperFT k (gammaOf ρ)
      = Zeta23.EF.literatureRHS k + Jcorr k := by
  obtain ⟨hsum, hfull⟩ := hEF1 k hk hkc
  refine ⟨hsum, ?_⟩
  obtain ⟨hintE, hEv⟩ := Efn_line_identity (c := 5/4) (by norm_num) (by norm_num) hk hkc
  change ∑' ρ : {ρ : ℂ | IsXiDerivZero ρ}, (xiDerivMult (ρ : ℂ) : ℂ) * Hfn k ρ = _
  rw [← hfull, Jcorr, ← hEv, ← mul_add, ← integral_add hintE (integrable_Hw_mul_dEE hF2 hk hkc)]
  congr 2; funext t; rw [logDeriv_xiDeriv_line_split' hF2 t]; simp only [Hw, HwC]; ring

end XiPrime
end Zeta23
