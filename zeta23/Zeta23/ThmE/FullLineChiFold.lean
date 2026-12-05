/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/FullLineChiFold.lean — auxiliary pieces for full_line_identity_chi
(Zeta23/ThmE/FullLineChi.lean), the χ-analogues of verticals_eq (FullLine.lean) and
zero_sum_limit (ZeroSumLimit.lean):
 • the two vertical sides of the rectangle [1−c,c]×[−R,R] for H·Λ_sym'/Λ_sym(·,χ) fold onto the
   line Re s = c: the left side is the χ⁻¹-term, by (Λ_sym'/Λ_sym)(1−s̄,χ) = −conj(Λ_sym'/Λ_sym)(s,χ)
   (FoldChi.logDeriv_completedLSym_one_sub_conj) and conj(Λ_sym'/Λ_sym)(s,χ) = (Λ_sym'/Λ_sym)(s̄,χ⁻¹)
   (FoldChi.logDeriv_completedLSym_inv_conj), then y ↦ −t;
 • the finite zero sums Σ_{|γ|<R_j} m_ρ H(ρ) → the absolutely convergent tsum over LZeros
   (EF_zero_sum_summable_chi).
-/
import Zeta23.ThmE.FullLineChi
import Zeta23.WeilEF.FullLine
import Zeta23.WeilEF.ZeroSumLimit
import Zeta23.ThmE.FoldChi

open Complex MeasureTheory Set Topology Filter DirichletCharacter
open scoped ComplexConjugate

noncomputable section

namespace Zeta23
namespace ThmE

open Zeta23.WeilEF

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- the folded full-line integrand for χ: H(c+it)·(Λ_sym'/Λ_sym)(c+it,χ) + H(1−c−it)·(Λ_sym'/Λ_sym)(c+it,χ⁻¹). -/
def FlineChi (χ : DirichletCharacter ℂ q) (k : ℝ → ℂ) (c : ℝ) (t : ℝ) : ℂ :=
  Hfn k ((c:ℂ) + t * I) * logDeriv (completedLSym χ) ((c:ℂ) + t * I)
    + Hfn k (1 - c - t * I) * logDeriv (completedLSym χ⁻¹) ((c:ℂ) + t * I)

/-! ## (V) the vertical sides -/

/-- Λ_sym'/Λ_sym(·,χ) is continuous along Re s = c > 1 (Λ_sym entire, zero-free there). -/
lemma continuous_logDeriv_completedLSym_line (hq : 1 < q) (hprim : χ.IsPrimitive) {c : ℝ} (hc1 : 1 < c) :
    Continuous fun t : ℝ => logDeriv (completedLSym χ) ((c : ℂ) + t * I) := by
  have hχ1 := ne_one_of_primitive hq hprim
  refine continuous_iff_continuousAt.mpr fun t => ?_
  have hΛ : AnalyticAt ℂ (completedLSym χ) ((c:ℂ) + t * I) :=
    (differentiable_completedLSym hχ1).analyticAt _
  have hne : completedLSym χ ((c:ℂ) + t * I) ≠ 0 := by
    intro h
    have hz := (completedLSym_eq_zero_iff hq hprim).mp h
    have : ((c:ℂ) + t * I).re < 1 := hz.2.2
    simp at this; linarith
  have h : ContinuousAt (logDeriv (completedLSym χ)) ((c:ℂ) + t * I) :=
    hΛ.deriv.continuousAt.div hΛ.continuousAt hne
  exact ContinuousAt.comp (f := fun t : ℝ => (c : ℂ) + t * I) h (by fun_prop)

/-- **(V) verticals fold for χ.** -/
theorem verticals_eq_chi (hq : 1 < q) (hprim : χ.IsPrimitive) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) (_hc2 : c ≤ 3/2) (R : ℝ) :
    VIntegral (fun s => Hfn k s * logDeriv (completedLSym χ) s) c (-R) R
      - VIntegral (fun s => Hfn k s * logDeriv (completedLSym χ) s) (1 - c) (-R) R
      = I • ∫ t in (-R)..R, FlineChi χ k c t := by
  have hχ1 := ne_one_of_primitive hq hprim
  exact verticals_fold_of hk hkc
    (continuous_logDeriv_completedLSym_line hq hprim hc1)
    (continuous_logDeriv_completedLSym_line (χ := χ⁻¹) hq (isPrimitive_inv hprim) hc1)
    (fun y => by
      have hs : ((1 - c : ℝ) : ℂ) + y * I = 1 - conj ((c : ℂ) + y * I) := by
        apply Complex.ext <;> simp
      rw [hs, logDeriv_completedLSym_one_sub_conj hq hprim,
        ← logDeriv_completedLSym_inv_conj hq hχ1]
      congr 2; apply Complex.ext <;> simp) R

/-! ## (Z) the zero-sum limit -/

/-- **(Z) zero-sum limit for χ.** -/
theorem zero_sum_limit_chi (hq : 1 < q) (hprim : χ.IsPrimitive) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {R : ℕ → ℝ} (hR : ∀ j : ℕ, (j : ℝ) + 7 ≤ R j ∧ R j ≤ (j : ℝ) + 8)
    {Z : ℕ → Finset ℂ}
    (hZ : ∀ j : ℕ, ((Z j : Set ℂ) = {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R j < ρ.im ∧ ρ.im < R j})) :
    Tendsto (fun j : ℕ => ∑ ρ ∈ Z j, (zeroMultL χ ρ : ℂ) * Hfn k ρ) atTop
      (𝓝 (∑' ρ : (LZeros (LSeam_of hq hprim)).carrier,
        ((LZeros (LSeam_of hq hprim)).mult ρ : ℂ) * Hfn k ρ)) :=
  zero_sum_limit_of (Zset := (LZeros (LSeam_of hq hprim)).carrier)
    (fun ρ => (zeroMultL χ ρ : ℂ) * Hfn k ρ) (EF_zero_sum_summable_chi hq hprim hk hkc)
    (monotone_of_unit_intervals (m := 7) fun j => ⟨(hR j).1, by linarith [(hR j).2]⟩)
    (fun j => by linarith [(hR j).1]) hZ

end ThmE
end Zeta23
