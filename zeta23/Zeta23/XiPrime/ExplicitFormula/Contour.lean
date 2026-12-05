/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
(EF1) contour step, generic in the function f — delegates to `Zeta23.WeilEF.rectangle_identity_entire`.
-/
import Zeta23.XiPrime.ExplicitFormula
import Zeta23.WeilEF.GenericEF

noncomputable section

namespace Zeta23
namespace XiPrime

open Complex Topology Filter Set MeasureTheory
open Zeta23.WeilEF (Hfn)

/-- `H = Hfn k` is entire (delegates to `Zeta23.WeilEF.differentiable_Hfn`). -/
theorem differentiable_Hfn {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k) (hkc : HasCompactSupport k) :
    Differentiable ℂ (Hfn k) :=
  Zeta23.WeilEF.differentiable_Hfn hk hkc

/-- **Generic rectangle identity** (delegates to `Zeta23.WeilEF.rectangle_identity_entire`). -/
theorem rectangle_identity_of {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    {c : ℝ} (hc : 1 - c < c) {Zset : Set ℂ} (hZ : ∀ s, f s = 0 ↔ s ∈ Zset)
    (hstrip : ∀ ρ ∈ Zset, 1 - c < ρ.re ∧ ρ.re < c) {R : ℝ} (hR : 0 ≤ R)
    (hgood : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c → f s ≠ 0) :
    ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | ρ ∈ Zset ∧ -R < ρ.im ∧ ρ.im < R}) ∧
      RectangleIntegral' (fun s => g s * logDeriv f s)
          (((1 - c : ℝ) : ℂ) - R * I) ((c : ℝ) + R * I)
        = ∑ ρ ∈ Z, (analyticOrderNatAt f ρ : ℂ) * g ρ :=
  Zeta23.WeilEF.rectangle_identity_entire hf hg hc hR hZ hstrip hgood

/-- **Rectangle identity for ξ′** under (F2): no pole terms. -/
theorem rectangle_identity (hF2 : XiDerivZerosInStrip) {k : ℝ → ℂ} (hk : ContDiff ℝ 2 k)
    (hkc : HasCompactSupport k) {c : ℝ} (hc1 : 1 < c) {R : ℝ} (hR : 0 ≤ R)
    (hgood : ∀ s : ℂ, (s.im = R ∨ s.im = -R) → 1 - c ≤ s.re → s.re ≤ c → xiDeriv s ≠ 0) :
    ∃ Z : Finset ℂ,
      ((Z : Set ℂ) = {ρ : ℂ | IsXiDerivZero ρ ∧ -R < ρ.im ∧ ρ.im < R}) ∧
      RectangleIntegral' (fun s => Hfn k s * logDeriv xiDeriv s)
          (((1 - c : ℝ) : ℂ) - R * I) ((c : ℝ) + R * I)
        = ∑ ρ ∈ Z, (xiDerivMult ρ : ℂ) * Hfn k ρ :=
  rectangle_identity_of xiDeriv_differentiable (differentiable_Hfn hk hkc) (by linarith)
    (Zset := {ρ : ℂ | IsXiDerivZero ρ}) (fun _ => Iff.rfl)
    (fun ρ hρ => by have h := hF2 ρ hρ; constructor <;> linarith [h.1, h.2])
    hR hgood

end XiPrime
end Zeta23
