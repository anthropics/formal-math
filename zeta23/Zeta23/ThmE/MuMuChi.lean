/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmE/MuMuChi.lean — [prop:mumu] for Dirichlet characters (Theorem E, paper sec 7.2):
the diagonal `μ_χ`-evaluation, proved by specializing `PrimeSide.prop_mumu_gen`.
-/
import Zeta23.ThmE.PrimeSideChi
import Zeta23.PrimeSideA.MuMu

noncomputable section

open MeasureTheory Real Set

namespace Zeta23
namespace ThmE

open Zeta23.PrimeSide

set_option linter.unusedVariables false in
/-- **[prop:mumu] for Dirichlet characters (Theorem E)**:
`𝓜[μ_χ, μ_χ] = 2π b L ∫_T^{2T} μ_χ² + O_{cϱ,κ,q}(l² log L)`. -/
theorem prop_mumu_chi_proved {κ q : ℕ} {cϱ lam : ℝ} (hΓq : GammaFactsChi κ q) (hq : 1 ≤ q)
    (hcheb : Zeta23.ChebyshevMertens) (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T (muq κ q) (muq κ q)
          - 2 * π * F.b * p.L * ∫ τ in p.T..(2 * p.T), muq κ q τ ^ 2|
        ≤ C * (Zeta23.l p.T ^ 2 * Real.log p.L)) := by
  obtain ⟨K, hK0, hKinc⟩ := muq_increment_bound hΓq hq
  obtain ⟨Ca, T₀a, hCa0, hT₀a⟩ := muq_abs_le κ q hΓq hq
  exact prop_mumu_gen cϱ lam hΓq.smooth.continuous hCa0.le hT₀a hK0 hK0
    (fun t ht r => by simpa [mul_add] using hKinc t ht r)

set_option linter.unusedVariables false in
/-- Interface-matching alias for `TracesChi` / `ThmDE`. -/
theorem prop_mumu_chi {κ q : ℕ} {c : ℕ → ℂ} {cϱ lam : ℝ} (hΓq : GammaFactsChi κ q)
    (_hc : CoeffOK q c) (hq : 1 ≤ q) (hlam : 0 < lam ∧ lam ≤ 1) :
    ∃ C : ℝ, EventuallyAtCore cϱ lam (fun p F =>
      |Mform F.Phi p.T (muq κ q) (muq κ q)
          - 2 * π * F.b * p.L * ∫ τ in p.T..(2 * p.T), muq κ q τ ^ 2|
        ≤ C * (Zeta23.l p.T ^ 2 * Real.log p.L)) := by
  obtain ⟨K, hK0, hKinc⟩ := muq_increment_bound hΓq hq
  obtain ⟨Ca, T₀a, hCa0, hT₀a⟩ := muq_abs_le κ q hΓq hq
  exact prop_mumu_gen cϱ lam hΓq.smooth.continuous hCa0.le hT₀a hK0 hK0
    (fun t ht r => by simpa [mul_add] using hKinc t ht r)

end ThmE
end Zeta23
