/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmDE/Mult.lean — **"Theorem D holds likewise" for Dirichlet L-functions** ([thm:E], last
clause), both the basic (`thmE_D₀`) and multiplicity-aware (`thmE_D₀_simple_mult`,
`thmE_D₀_dist_mult`) bounds for every primitive χ mod q > 1 and Mathlib's
`DirichletCharacter.LFunction χ`, with NO hypotheses.
-/
import Zeta23.ThmE.Final
import Zeta23.ThmD.Concrete
import Zeta23.ThmD.Limit
import Zeta23.ThmD.Mult
import Zeta23.ThmD.ZeroSideD

noncomputable section

open Filter Asymptotics Topology Real Set MeasureTheory RHLinalg
open scoped BigOperators ArithmeticFunction

namespace Zeta23

namespace Params

private theorem atD_trGtildeChi {P : Params} (hP : P.Valid) (κ q : ℕ) (c : ℕ → ℂ) (T : ℝ) :
    ThmE.trGtildeChi (P.atD T) κ q c T = ThmE.trGtChiA κ q c (P.toSetting T) (P.localFunD T) := by
  rw [← ThmE.trGtChiA_concrete (P.atD T) κ q c T, atD_localFun T hP]; rfl

private theorem atD_trGtildeSqChi {P : Params} (hP : P.Valid) (κ q : ℕ) (c : ℕ → ℂ) (T : ℝ) :
    ThmE.trGtildeSqChi (P.atD T) κ q c T
      = ThmE.trGt2ChiA κ q c (P.toSetting T) (P.localFunD T) := by
  rw [← ThmE.trGt2ChiA_concrete (P.atD T) κ q c T, atD_localFun T hP]; rfl

end Params

namespace ThmDE

open Assembly ThmD ThmE

/-! ## Coprime partial summation, concrete χ-D data, and zero-side H-EF bridge -/

private theorem sumA2gCoprime_close {q : ℕ} (hchebq : ChebyshevMertensCoprime q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (L X : ℝ) (g : ℝ → ℝ), 8 ≤ L → X = Real.exp L →
      Differentiable ℝ g → Continuous (deriv g) → (∀ y : ℝ, |deriv g y| ≤ 2) →
      (∀ y : ℝ, L ≤ y → g y = 0) →
      |sumA2gCoprime q X g - ∫ y in (0 : ℝ)..L, g y * y| ≤ C * L ^ 2 := by
  classical
  obtain ⟨C₀, hC₀⟩ := hchebq.cheb2a
  set c : ℕ → ℝ := fun n => if Nat.Coprime n q then (Λ n : ℝ) ^ 2 / n else 0 with hcdef
  refine ⟨2 * |C₀| + 10, by positivity, fun L X g hL hX hgd hg'c hg'le hgsupp => ?_⟩
  have e : sumA2gCoprime q X g = ∑ n ∈ PrimeSide.primeRange X, c n * g (Real.log n) := by
    rw [sumA2gCoprime, PrimeSide.primeRange, Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ => by simp only [hcdef]; split_ifs <;> simp
  rw [e]
  exact abel_sum_close (c := c) (by simp [hcdef]) (by simp [hcdef])
    (fun t ht => by simpa [Finset.sum_filter, hcdef] using hC₀ t ht) L X g hL hX hgd hg'c hg'le hgsupp

private def concreteDataDChi (P : Params) (κ q : ℕ) (c : ℕ → ℂ) (Z : ZeroConfig) : DataD P :=
  { concreteDataChiOf P κ q c P.localFunD Z with
    JT := fun T => 2 / P.L T ^ 3 * ∫ y in (0 : ℝ)..(P.L T), (P.localFunD T).g y * y }

private theorem eventually_GzGpDChi (Z : ZeroConfig) {κ q : ℕ} {c : ℕ → ℂ} {P : Params}
    (hP : P.Valid) (hEF : ExplicitFormulaPaperChi κ q c Z) :
    ∀ᶠ T in atTop, Z.Gz (P.atD T) T = GpChi (P.atD T) κ q c T :=
  (eventually_w8 hP).mono fun T h8 =>
    let ⟨hL, hC, hS⟩ := atD_smooth_support hP h8
    Z.Gz_eq_GpChi (P.atD T) κ q c T hEF hL hC hS

/-- Shared concrete-χ-D inputs for the §6 endgame abstracts. -/
private abbrev ConcreteDChiSetup (Z : ZeroConfig) (P : Params) (κ q : ℕ) (cf : ℕ → ℂ) : Prop :=
  ConcreteDSetupG Z P (lam1q P q) (concreteDataDChi P κ q cf Z).aT
    (concreteDataDChi P κ q cf Z).bT (concreteDataDChi P κ q cf Z).JT
    (concreteDataDChi P κ q cf Z).trG (concreteDataDChi P κ q cf Z).trG2

private theorem concreteDChiSetup (Z : ZeroConfig) (κ : ℕ) {q : ℕ} (hq : 1 ≤ q) (cf : ℕ → ℂ)
    (hcu : CoeffUnimodular q cf) (H : PaperInputsChi κ q cf Z) (P : Params) (hP : P.Valid) :
    ConcreteDChiSetup Z P κ q cf := by
  have hLoc := localHypsCoreD_eventually hP
  have hGzGp := eventually_GzGpDChi Z hP H.EF
  exact concreteDSetupG_of Z P hP
    ⟨concreteTraceFactsBaseChi hP hq hcu H hLoc, concreteAbRangeD hP hLoc,
      concreteSumJD hP (sumA2gCoprime q) (sumA2gCoprime_close H.chebq)⟩ rfl rfl
    (tendsto_cRatio_of hP.lam_pos hP.lam_le_one (tendsto_lam1q hP hq) (tendsto_aD hP) (tendsto_bD hP) (tendsto_JD hP))
    H.RvM.local_count
    (hGzGp.mono fun T hGG => by rw [rtrace_hat, hGG, rtrace_tilde_GpChi, Params.atD_trGtildeChi hP κ q cf T, Params.atD_a T hP]; rfl)
    (hGzGp.mono fun T hGG => by rw [frobSq_hat, hGG, frobSq_tilde_GpChi, Params.atD_trGtildeSqChi hP κ q cf T, Params.atD_a T hP]; rfl)

/-! ## Abstract fixed-λ bounds and unconditional Dirichlet headlines -/

/-- **Theorem D for L(s,χ) at fixed λ ∈ (0,1), abstract zero configuration with the χ-inputs**. -/
theorem thmDChi_lam_abstract (Z : ZeroConfig) (κ : ℕ) {q : ℕ} (hq : 1 ≤ q) (cf : ℕ → ℂ)
    (hcu : CoeffUnimodular q cf) (H : PaperInputsChi κ q cf Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) :
    DyadicLowerBound (HD P.lam) (fun T => Z.N0star T (2 * T)) (fun T => Z.N T (2 * T)) := by
  simpa only [HD, one_div] using (concreteDChiSetup Z κ hq cf hcu H P hP).thmD_lam hP hlam
    (tendsto_N_atTop_chi q Z hq H.RvM)
    (fun _ h => isLittleO_N_of_isLittleO_Tl_chi q Z hq H.RvM h)

/-- both mult lines at fixed λ ∈ (0,1), abstract zero configuration with the χ-inputs. -/
theorem thmDChi_mult_lam_abstract (Z : ZeroConfig) (κ : ℕ) {q : ℕ} (hq : 1 ≤ q) (cf : ℕ → ℂ)
    (hcu : CoeffUnimodular q cf) (H : PaperInputsChi κ q cf Z) (P : Params) (hP : P.Valid)
    (hlam : P.lam < 1) :
    DyadicLowerBound (HD P.lam) (fun T => Z.N0s T (2 * T)) (fun T => Z.N T (2 * T)) ∧
    DyadicLowerBound (GD P.lam) (fun T => Z.Nd T (2 * T)) (fun T => Z.N T (2 * T)) :=
  (concreteDChiSetup Z κ hq cf hcu H P hP).thmD_mult_pair hP hlam
    (tendsto_N_atTop_chi q Z hq H.RvM)
    (fun _ h => isLittleO_N_of_isLittleO_Tl_chi q Z hq H.RvM h)

section Dirichlet

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

private theorem thmE_D_lam (hq : 1 < q) (hprim : χ.IsPrimitive) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) :
    DyadicLowerBound (HD lam) (fun T => N0starL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) := by
  have hP := paramsOf_valid taperProfile_stdProfile h0 h1.le
  simpa [paramsOf] using thmDChi_lam_abstract (LZeros (LSeam_of hq hprim)) (parity χ) (by omega)
    (coeff χ) (coeffUnimodular_of_primitive hq hprim) (paperInputsChi_L hq hprim)
    (paramsOf stdProfile lam) hP h1

private theorem thmE_D_mult_lam (hq : 1 < q) (hprim : χ.IsPrimitive) {lam : ℝ} (h0 : 0 < lam)
    (h1 : lam < 1) :
    DyadicLowerBound (HD lam) (fun T => N0simpleL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) ∧
    DyadicLowerBound (GD lam) (fun T => NdistL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) := by
  have hP := paramsOf_valid taperProfile_stdProfile h0 h1.le
  simpa [paramsOf] using thmDChi_mult_lam_abstract (LZeros (LSeam_of hq hprim)) (parity χ)
    (by omega) (coeff χ) (coeffUnimodular_of_primitive hq hprim) (paperInputsChi_L hq hprim)
    (paramsOf stdProfile lam) hP h1

/-- **[thm:E] "Theorem D holds likewise", first constant, NO hypotheses**. -/
theorem thmE_D₀ (hq : 1 < q) (hprim : χ.IsPrimitive) :
    DyadicLowerBound (HD 1) (fun T => N0starL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) :=
  dyadic_of_eps_form eps_form_HD fun _ h0 h1 => thmE_D_lam hq hprim h0 h1

/-- **0.6725… of the zeros of L(s,χ) are SIMPLE AND ON THE CRITICAL LINE, UNCONDITIONAL**. -/
theorem thmE_D₀_simple_mult (hq : 1 < q) (hprim : χ.IsPrimitive) :
    DyadicLowerBound (HD 1) (fun T => N0simpleL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) :=
  dyadic_of_eps_form eps_form_HD fun _ h0 h1 => (thmE_D_mult_lam hq hprim h0 h1).1

/-- **(3 − 1/c₁*)/2 = 0.83625… of the zeros of L(s,χ) are DISTINCT, UNCONDITIONAL.** -/
theorem thmE_D₀_dist_mult (hq : 1 < q) (hprim : χ.IsPrimitive) :
    DyadicLowerBound (GD 1) (fun T => NdistL χ T (2 * T)) (fun T => NcountL χ T (2 * T)) :=
  dyadic_of_eps_form eps_form_GD fun _ h0 h1 => (thmE_D_mult_lam hq hprim h0 h1).2

end Dirichlet

end ThmDE
end Zeta23

end
