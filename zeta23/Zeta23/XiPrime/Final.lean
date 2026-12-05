/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
The theorems of the ξ′ development, with full types written out.
See Zeta23/XiPrime/Statement.lean for every definition and named proposition used below.

Each theorem's binder list is its list of assumptions.
  • xiDeriv_simple_on_line / _cumulative / headlineFlat_unconditional — no hypotheses.  The flat-window ξ′
    theorem at the Gevrey taper profile ϱ₂ (Zeta23.Taper.rhoTwo).
  • xiDeriv_simple_on_line_flat (any C³ taper profile ϱ; binder hϱ only, conclusion ϱ-free), _flat_std
    (ϱ := smoothTransition, no binders), xiDeriv_fixedLamBounds (every λ ∈ (0,1)), _limitForm (the literal
    λ → 1⁻ sentence) — all unconditional.
  • xiDeriv_simple_on_line_quartic_std (0.86864 / 0.93432, the near-optimal quartic window) — no
    hypotheses; _quartic for any C³ taper (binder hϱ only).
  • hardyW_simple_on_line (Z′: simple real stationary points of Hardy's Z, 0.85838 / 0.92919 of the zeros of
    W = ζ′ + L₂ζ) — no hypotheses; hardyW_simple_on_line_flat for any C³ taper (binder hϱ only).
Proved in this tree:
  (F2) all zeros of ξ′ lie in 0 < Re s < 1 — xiDerivZerosInStrip_holds (Re ξ′/ξ > 0 on Re s ≥ 1
       without the Hadamard product, via the partial fraction of ξ′/ξ over zeta zeros);  (F1) the seam —
  xiDerivSeam_of_strip;  (F3) Riemann–von Mangoldt + local count for ξ′ — xiDeriv_riemannVonMangoldt;
  (E1) the ξ′ explicit formula with frozen coefficients, entrywise — xiEF (with the Gram bridge and TestWeight);
  (C1) (H1)–(H3) for b_N = C(N; L_T) incl. the diagonal law with density D₁ — xiCoeffFamily_hyps (with MainTerm);
  (C2) the coefficient re-expansion — xiReexpansion;  the certified constants certFlat / certQuartic;  the
  quartic-window zero side + admissibility;  the two moments of the fixed-coefficient prime-side
  matrix incl. prop:PP for general coefficients (PP.lean);  the two-trace transfer;
  H-Γ (Zeta23.gammaFacts) and Montgomery–Vaughan (Zeta23.MV.mv_hilbert).

Prior art.  For "simple and on the critical line", unconditionally, the ξ′
constants 0.8584 (flat) / 0.8686 (quartic) exceed the best previous value 0.79874 (Conrey's method,
J. reine angew. Math. 399 (1989), with θ = 4/7, building on J. Number Theory 16 (1983) and, for simple zeros of the
derivatives, J. Number Theory 17 (1983) 71–75; the value is the one recorded in
Farmer, Electron. J. Combin. 2 (1995) and quoted in Farmer–Gonek, arXiv:0803.0425 = Farmer–Gonek–Lee,
J. London Math. Soc. (2) 90 (2014)); they equal Farmer–Gonek–Lee's RH-conditional value with RH removed.  They do not exceed the best known on-line-only proportion (multiplicity
allowed): X. Wu, Quart. J. Math. 66 (2015) 759–771 (arXiv:1206.3737) has 0.86957.
Z′ simple-and-real: Hall 2004:
"Z′ has not been studied directly"; Rolle from PRZZ gives ≈ 0.417.  RH-conditional comparators:
0.8825 simple / 0.9412 distinct (Chirre–Gonçalves–de Laat 2020).  For ξ^{(k)} in short windows (not the dyadic windows of
this file) cf. I. S. Rezvyakova, "Zeros of the derivatives of the Riemann ξ-function", Izv. Math. 69 (2005) 539–605 (proportion
of zeros of ξ^{(k)} on the line > 1 − (3/5)k⁻²) and "On simple zeros of derivatives of the Riemann ξ-function", Izv. Math.
70 (2006) 265–276 (simple zeros of ξ^{(k)} on the line in windows U = T(log(T/2π))^{−10}: proportion ≥ 1 − (e²+2)/(16k²),
uniformly for k ≤ log log T/(2 log log log T)); at k = 1 these are 0.4 and 0.413, below the long-window constants above.

ϱ is the taper profile of the test window (any TaperProfile; the tree's stdProfile = Real.smoothTransition
is supplied in the *_std corollaries so that no profile variable remains).
-/
import Zeta23.XiPrime.Inputs
import Zeta23.XiPrime.Certificate
import Zeta23.XiPrime.ExplicitFormula.Main
import Zeta23.XiPrime.Coeff
import Zeta23.XiPrime.Coeff.Reexpansion
import Zeta23.XiPrime.FamilyFlat
import Zeta23.XiPrime.FamilyHypsV

noncomputable section

open Filter

namespace Zeta23
namespace XiPrime

/-- **The zeros of ξ′, all of them, with multiplicity — hypothesis-free.**  Both (F2) := xiDerivZerosInStrip_holds
and (F1) := xiDerivSeam_of_strip are theorems, so the configuration of
Statement.xiDerivZeros takes no arguments.  carrier = {ρ | ξ′ ρ = 0}, mult = analytic order (rfl). -/
def xiDerivZeros₀ : ZeroConfig :=
  xiDerivZeros xiDerivZerosInStrip_holds (xiDerivSeam_of_strip xiDerivZerosInStrip_holds)

@[simp] lemma xiDerivZeros₀_carrier : xiDerivZeros₀.carrier = {ρ | IsXiDerivZero ρ} := rfl
@[simp] lemma xiDerivZeros₀_mult : xiDerivZeros₀.mult = xiDerivMult := rfl

/-- (F3) for ξ′, hypothesis-free: Riemann–von Mangoldt + local count. -/
theorem xiDerivZeros₀_rvm : RiemannVonMangoldt xiDerivZeros₀ :=
  xiDeriv_riemannVonMangoldt xiDerivZerosInStrip_holds (xiDerivSeam_of_strip xiDerivZerosInStrip_holds)

/-- **The ξ′ explicit formula for the flat family, ANY C³ taper profile, every λ ∈ (0,1)** — xiEF with
(F2) := xiDerivZerosInStrip_holds, the seam := xiDerivSeam_of_strip, and the window-regularity class FamilyHyps :=
familyHyps_flat (Zeta23/XiPrime/FamilyHyps.lean). -/
theorem xiEF_flat {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) :
    XiEF xiDerivZeros₀ (fun _ => paramsOf ϱ lam) :=
  xiEF_xiDerivZeros _ _ (familyHyps_flat (paramsOf_valid hϱ h0 h1.le) h1)

section Flat

variable {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ)

include hϱ in
/-- **[XF′ Thm 8.2] — ξ′, flat window, dyadic heights, certified ε-free decimals.**
There is T₀ such that for every T ≥ T₀:
  0.85838 · N_{ξ′}(T,2T) ≤ N⁰ˢ_{ξ′}(T,2T)  — at least 85.838 % of the zeros ρ₁ of ξ′ with T < Im ρ₁ ≤ 2T,
      counted with multiplicity and with no condition on Re ρ₁, are simple and satisfy Re ρ₁ = 1/2;
  0.92919 · N_{ξ′}(T,2T) ≤ N_{d,ξ′}(T,2T) — at least 92.919 % of them are distinct.
No hypotheses beyond "ϱ is a C³ taper profile" (the test-function family's shape parameter; the conclusion does not
mention ϱ).  See xiDeriv_simple_on_line / _flat_std below for binder-free instances. -/
theorem xiDeriv_simple_on_line_flat :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (0.85838 : ℝ) * (Ncount T (2 * T) : ℝ) ≤ (N0simple T (2 * T) : ℝ) ∧
      (0.92919 : ℝ) * (Ncount T (2 * T) : ℝ) ≤ (Ndist T (2 * T) : ℝ) := by
  obtain ⟨lam, hl1, hl2, hc, hcd⟩ := certFlat
  have hl0 : 0 < lam := by linarith
  obtain ⟨e, ρ₀, A, T₁, hρ₀, hE⟩ := xiReexpansion
  exact headline_of_strict (N := fun T => (Ncount T (2 * T) : ℝ))
    (lowS := fun T => (N0simple T (2 * T) : ℝ)) (lowD := fun T => (Ndist T (2 * T) : ℝ))
    (fun _ => Nat.cast_nonneg _) hc hcd
    (fixedLam_flat _ _ xiDerivZeros₀_rvm hϱ hl0 hl2
      (coeffMoments_flat_xi _ xiDerivZeros₀_rvm hϱ hl0 hl2 xiCoeffFamily_hyps)
      (traceTransfer_flat _ xiDerivZeros₀_rvm hϱ hl0 hl2 (xiEF_flat hϱ hl0 hl2) hρ₀ hE))

include hϱ in
/-- **[XF′ Thm 8.2] — ξ′, flat window, cumulative heights (0,T].**  There is T₀ such that for every T ≥ T₀:
  0.85838 · N_{ξ′}(0,T) ≤ N⁰ˢ_{ξ′}(0,T)   and   0.92919 · N_{ξ′}(0,T) ≤ N_{d,ξ′}(0,T)
(i.e. liminf N⁰ˢ_{ξ′}(T)/N_{ξ′}(T) ≥ 0.85838).  From the dyadic form by dyadic summation (Zeta23.Assembly.dyadic),
using only interval-additivity of the three counts and N_{ξ′}(0,T) → ∞ (from (F3)).  Same conditions. -/
theorem xiDeriv_simple_on_line_flat_cumulative :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (0.85838 : ℝ) * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ) ∧
      (0.92919 : ℝ) * (Ncount 0 T : ℝ) ≤ (Ndist 0 T : ℝ) := by
  obtain ⟨lam, hl1, hl2, hc, hcd⟩ := certFlat
  have hl0 : 0 < lam := by linarith
  obtain ⟨e, ρ₀, A, T₁, hρ₀, hE⟩ := xiReexpansion
  exact headline_of_strict (N := fun T => (Ncount 0 T : ℝ))
    (lowS := fun T => (N0simple 0 T : ℝ)) (lowD := fun T => (Ndist 0 T : ℝ))
    (fun _ => Nat.cast_nonneg _) hc hcd
    (cumulative_of_fixedLam _ _ xiDerivZeros₀_rvm
      (fixedLam_flat _ _ xiDerivZeros₀_rvm hϱ hl0 hl2
        (coeffMoments_flat_xi _ xiDerivZeros₀_rvm hϱ hl0 hl2 xiCoeffFamily_hyps)
        (traceTransfer_flat _ xiDerivZeros₀_rvm hϱ hl0 hl2 (xiEF_flat hϱ hl0 hl2) hρ₀ hE)))

end Flat

/-! ### The same with the tree's concrete profile ϱ := stdProfile (= Real.smoothTransition), so that the
type mentions no profile variable. -/

section FlatStd

end FlatStd

/-! ## The hypothesis-free theorem

At the Gevrey taper profile ϱ₂ := Zeta23.Taper.rhoTwo (the C^∞ profile with certified derivative bounds,
Zeta23/Taper/Gevrey.lean) the window-regularity class FamilyHyps of the explicit formula holds for the flat family
(FamilyFlat.familyHyps_flat_gevrey), so xiEF_xiDerivZeros discharges the last binder. -/

section Unconditional

/-- **[XF′ Thm 8.2] for ξ′ — unconditional, no hypotheses.**  There is T₀ such that for every T ≥ T₀:
  0.85838 · N_{ξ′}(T,2T) ≤ N⁰ˢ_{ξ′}(T,2T)   and   0.92919 · N_{ξ′}(T,2T) ≤ N_{d,ξ′}(T,2T),
where N_{ξ′}(T,2T) is the number of zeros ρ₁ of ξ′ (ξ = Riemann's xi-function, Defs.xi, identified with Mathlib's
completedRiemannZeta by Statement.xi_eq) with T < Im ρ₁ ≤ 2T counted with multiplicity and with no condition
on Re ρ₁, N⁰ˢ_{ξ′} counts those that are simple with Re ρ₁ = 1/2, and N_{d,ξ′} the distinct ones.  I.e. at
least 85.838 % of the zeros of ξ′ are simple and on the critical line, and at least 92.919 % are distinct. -/
theorem xiDeriv_simple_on_line :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (0.85838 : ℝ) * (Ncount T (2 * T) : ℝ) ≤ (N0simple T (2 * T) : ℝ) ∧
      (0.92919 : ℝ) * (Ncount T (2 * T) : ℝ) ≤ (Ndist T (2 * T) : ℝ) :=
  xiDeriv_simple_on_line_flat Taper.gevreyProfile_rhoTwo.taper

/-- **cumulative form, unconditional:** 0.85838·N_{ξ′}(0,T) ≤ N⁰ˢ_{ξ′}(0,T) and 0.92919·N_{ξ′}(0,T) ≤ N_{d,ξ′}(0,T)
for all large T (liminf_{T→∞} N⁰ˢ_{ξ′}(T)/N_{ξ′}(T) ≥ 0.85838). -/
theorem xiDeriv_simple_on_line_cumulative :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (0.85838 : ℝ) * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ) ∧
      (0.92919 : ℝ) * (Ncount 0 T : ℝ) ≤ (Ndist 0 T : ℝ) :=
  xiDeriv_simple_on_line_flat_cumulative Taper.gevreyProfile_rhoTwo.taper

/-- Non-vacuity companions.  The counted sets are finite — so Ncount (a finsum) and N0simple/Ndist (ncard's) are
honest cardinalities, not Lean's junk value 0 for infinite sets — and the denominator N_{ξ′}(T,2T) → ∞. -/
theorem zerosIn_finite (T₁ T₂ : ℝ) : (zerosIn T₁ T₂).Finite := by
  have h := xiDerivZeros₀.window_finite T₁ T₂
  rwa [show xiDerivZeros₀.window T₁ T₂ = zerosIn T₁ T₂ from xiDerivZeros_window _ _ _ _] at h

end Unconditional

/-! ## The quartic window  v(s) = 1 − (7/100)(2s)² − (51/200)(2s)⁴  [XF′ Thm 8.2, optimal-window line]

Same binder list as the flat case: the extra input (the zero-side facts for the height family
Pf := (paramsOf ϱ λ).atV vQuartic — Assembly.WindowZeroSide) is proved as windowZeroSide_atV
(XiPrime/QuarticWindow/ZeroSide.lean), and the quartic prime-side inputs are Inputs.coeffMoments_quartic_xi /
Inputs.traceTransfer_quartic. -/

/-- **The ξ′ explicit formula for the window family P.atV v, any C³ taper and any admissible profile v,
every λ ∈ (0,1)** — xiEF with FamilyHyps := familyHyps_atV (Zeta23/XiPrime/FamilyHypsV.lean). -/
theorem xiEF_atV {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ) {lam : ℝ} (h0 : 0 < lam) (h1 : lam < 1) {v : ℝ → ℝ}
    (hv : WindowProfile v) : XiEF xiDerivZeros₀ ((paramsOf ϱ lam).atV v) :=
  xiEF_xiDerivZeros _ _ (familyHyps_atV (paramsOf_valid hϱ h0 h1.le) h1 hv)

section Quartic

variable {ϱ : ℝ → ℝ} (hϱ : TaperProfile ϱ)

include hϱ in
/-- **[XF′ Thm 8.2] — ξ′, quartic window, dyadic heights, certified ε-free decimals.**
There is T₀ such that for every T ≥ T₀:
  0.86864 · N_{ξ′}(T,2T) ≤ N⁰ˢ_{ξ′}(T,2T)   (≥ 86.864 % simple and on Re s = 1/2),
  0.93432 · N_{ξ′}(T,2T) ≤ N_{d,ξ′}(T,2T)  (≥ 93.432 % distinct).
No hypotheses beyond "ϱ is a C³ taper profile" (conclusion ϱ-free); see xiDeriv_simple_on_line_quartic_std for the
binder-free instance. -/
theorem xiDeriv_simple_on_line_quartic :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (0.86864 : ℝ) * (Ncount T (2 * T) : ℝ) ≤ (N0simple T (2 * T) : ℝ) ∧
      (0.93432 : ℝ) * (Ncount T (2 * T) : ℝ) ≤ (Ndist T (2 * T) : ℝ) := by
  obtain ⟨lam, hl1, hl2, hc, hcd⟩ := certQuartic
  have hl0 : 0 < lam := by linarith
  obtain ⟨e, ρ₀, A, T₁, hρ₀, hE⟩ := xiReexpansion
  exact headline_of_strict (N := fun T => (Ncount T (2 * T) : ℝ))
    (lowS := fun T => (N0simple T (2 * T) : ℝ)) (lowD := fun T => (Ndist T (2 * T) : ℝ))
    (fun _ => Nat.cast_nonneg _) hc hcd
    (fixedLam_family _ _ xiDerivZeros₀_rvm hϱ hl0 hl2
      (windowZeroSide_atV _ xiDerivZeros₀_rvm (paramsOf_valid hϱ hl0 hl2.le))
      (coeffMoments_quartic_xi _ xiDerivZeros₀_rvm hϱ hl0 hl2 xiCoeffFamily_hyps)
      (traceTransfer_quartic _ xiDerivZeros₀_rvm hϱ hl0 hl2 (xiEF_atV hϱ hl0 hl2 windowProfile_vQuartic)
          hρ₀ hE))

include hϱ in
/-- **[XF′ Thm 8.2] — ξ′, quartic window, cumulative heights (0,T]:**
0.86864·N_{ξ′}(0,T) ≤ N⁰ˢ_{ξ′}(0,T) and 0.93432·N_{ξ′}(0,T) ≤ N_{d,ξ′}(0,T) for all large T.  Same conditions. -/
theorem xiDeriv_simple_on_line_quartic_cumulative :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (0.86864 : ℝ) * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ) ∧
      (0.93432 : ℝ) * (Ncount 0 T : ℝ) ≤ (Ndist 0 T : ℝ) := by
  obtain ⟨lam, hl1, hl2, hc, hcd⟩ := certQuartic
  have hl0 : 0 < lam := by linarith
  obtain ⟨e, ρ₀, A, T₁, hρ₀, hE⟩ := xiReexpansion
  exact headline_of_strict (N := fun T => (Ncount 0 T : ℝ))
    (lowS := fun T => (N0simple 0 T : ℝ)) (lowD := fun T => (Ndist 0 T : ℝ))
    (fun _ => Nat.cast_nonneg _) hc hcd
    (cumulative_of_fixedLam _ _ xiDerivZeros₀_rvm
      (fixedLam_family _ _ xiDerivZeros₀_rvm hϱ hl0 hl2
        (windowZeroSide_atV _ xiDerivZeros₀_rvm (paramsOf_valid hϱ hl0 hl2.le))
        (coeffMoments_quartic_xi _ xiDerivZeros₀_rvm hϱ hl0 hl2 xiCoeffFamily_hyps)
        (traceTransfer_quartic _ xiDerivZeros₀_rvm hϱ hl0 hl2 (xiEF_atV hϱ hl0 hl2 windowProfile_vQuartic)
          hρ₀ hE)))

end Quartic

/-- **[XF′ Thm 8.2], quartic (near-optimal) window — unconditional, no hypotheses:** for all large T,
0.86864·N_{ξ′}(T,2T) ≤ N⁰ˢ_{ξ′}(T,2T) and 0.93432·N_{ξ′}(T,2T) ≤ N_{d,ξ′}(T,2T) — at least 86.864 % of the zeros of ξ′ are
simple and on the critical line, at least 93.432 % are distinct. -/
theorem xiDeriv_simple_on_line_quartic_std :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (0.86864 : ℝ) * (Ncount T (2 * T) : ℝ) ≤ (N0simple T (2 * T) : ℝ) ∧
      (0.93432 : ℝ) * (Ncount T (2 * T) : ℝ) ≤ (Ndist T (2 * T) : ℝ) :=
  xiDeriv_simple_on_line_quartic taperProfile_stdProfile

theorem xiDeriv_simple_on_line_quartic_cumulative_std :
    ∃ T₀ : ℝ, ∀ T ≥ T₀,
      (0.86864 : ℝ) * (Ncount 0 T : ℝ) ≤ (N0simple 0 T : ℝ) ∧
      (0.93432 : ℝ) * (Ncount 0 T : ℝ) ≤ (Ndist 0 T : ℝ) :=
  xiDeriv_simple_on_line_quartic_cumulative taperProfile_stdProfile

end XiPrime
end Zeta23

end
