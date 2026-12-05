/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/ContourChi.lean — Rectangle identity for H·Λ_sym'/Λ_sym(·,χ)
(primitive χ mod q > 1): instantiation of `Zeta23.WeilEF.rectangle_identity_entire`.
-/
import Zeta23.ThmE.VerticalLineChi
import Zeta23.ThmE.CountByIntegralChi
import Zeta23.WeilEF.GenericEF

noncomputable section

set_option backward.isDefEq.respectTransparency false

open Complex MeasureTheory Real Set Topology Filter DirichletCharacter
open scoped BigOperators

namespace Zeta23
namespace ThmE

open Zeta23.WeilEF

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- **Rectangle identity for L(s,χ)** at a zero-free height R (no pole terms):
`(1/2πi)∮_{[1−c,c]×[−R,R]} H·Λ'/Λ(·,χ) = Σ_{|γ|<R} m_ρ H(ρ)`. -/
theorem rectangle_identity_chi (hq : 1 < q) (hprim : χ.IsPrimitive)
    {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k)
    {c : ℝ} (hc1 : 1 < c) (_hc2 : c ≤ 3/2) {R : ℝ} (hR : 7 ≤ R)
    (hgood : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c →
      completedLFunction χ s ≠ 0) :
    ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | IsNontrivialZeroL χ ρ ∧ -R < ρ.im ∧ ρ.im < R}) ∧
      RectangleIntegral' (fun s => Hfn k s * logDeriv (completedLSym χ) s)
          ((1 - c : ℝ) - R * I) ((c : ℝ) + R * I)
        = ∑ ρ ∈ Z, (zeroMultL χ ρ : ℂ) * Hfn k ρ := by
  have hχ1 : χ ≠ 1 := ne_one_of_primitive hq hprim
  obtain ⟨Z, hZcoe, hrect⟩ := rectangle_identity_entire
    (differentiable_completedLSym hχ1) (differentiable_Hfn hk hkc) (by linarith) (by linarith)
    (Zset := {ρ : ℂ | IsNontrivialZeroL χ ρ}) (fun s => completedLSym_eq_zero_iff hq hprim)
    (fun ρ hρ => ⟨by linarith [hρ.2.1], by linarith [hρ.2.2]⟩)
    (fun s him h1 h2 h0 => hgood s him h1 h2 ((completedLSym_eq_zero_iff' s).mp h0))
  refine ⟨Z, hZcoe, hrect.trans (Finset.sum_congr rfl fun ρ hρ => ?_)⟩
  have h1 : IsNontrivialZeroL χ ρ := (by rw [← Finset.mem_coe, hZcoe] at hρ; exact hρ.1)
  rw [analyticOrderNatAt_completedLSym hq hχ1 h1.2.1]

end ThmE
end Zeta23
