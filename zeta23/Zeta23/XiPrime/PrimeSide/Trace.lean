/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Part of the Zeta23 formalization.

Zeta23/XiPrime/PrimeSide/Trace.lean — generalised-coefficient prime side:
[prop:trace] for the density `ν = μ + cΠ·Π_X + P_c` with arbitrary complex coefficients (`c 1 = 0`),
dispatched directly via `PrimeSide.prop_trace_generic`.
-/
import Zeta23.XiPrime.PrimeSide.Density

noncomputable section

open Real Filter MeasureTheory Set Finset
open scoped BigOperators

namespace Zeta23
namespace XiPrime

open PrimeSide

variable {cϱ : ℝ} {p : Setting} {F : LocalFun}

/-- Integrability of `φ̂(r)² P_c(t+r)` (`Pc = PcDir`). -/
lemma Pc_part_integrable (hF : LocalHypsCore cϱ p F) (c : ℕ → ℂ) (t : ℝ) :
    Integrable (fun r => F.phiHat r ^ 2 * Pc p.X c (t + r)) :=
  PcDir_part_integrable hF.toCoreW c t

abbrev Pc_part_eq := @PrimeSide.PcDir_part_eq
abbrev sum_Pc_part_bound := @PrimeSide.sum_PcDir_part_bound

/-- **[prop:trace] for `ν = μ + cΠ·Π_X + P_c`** with arbitrary complex coefficients (`c 1 = 0`):
`|tr G̃(ν) − a L N| ≤ C · (L √X + L · S₁(c; X))` for `T ≥ T₀` and every `N` with
`|N − Tℓ₁/2π| ≤ A·l`. -/
theorem prop_trace_W (cϱ lam : ℝ) (hΓ : Zeta23.GammaFacts) (hlam : 0 < lam ∧ lam ≤ 1)
    (cPi A : ℝ) :
    ∃ C T₀ : ℝ, ∀ (p : Setting) (F : LocalFun) (c : ℕ → ℂ), p.lam = lam → T₀ ≤ p.T →
      LocalHypsCore cϱ p F → c 1 = 0 → ∀ N : ℝ, |N - p.T * p.ell1 / (2 * π)| ≤ A * p.l →
      |trGtW cPi c p F - F.a * p.L * N| ≤ C * (p.L * Real.sqrt p.X + p.L * S1 c p.X) :=
  prop_trace_generic cϱ lam (gammaFacts_toFor hΓ) le_rfl hlam cPi A

end XiPrime
end Zeta23
