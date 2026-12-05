/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Unconditional.lean — auditor's entry point.

ONE theorem, NO hypotheses: at least two thirds of the nontrivial zeros of the Riemann zeta
function lie on the critical line (asymptotic proportion, dyadic and cumulative ε-forms), together
with Theorems B (half are simple and on the line) and C (three quarters are distinct).

To audit: (1) #print axioms Zeta23.thmA₀ — expect [propext, Classical.choice, Quot.sound];
(2) read the definitions below — everything the statement mentions is defined in
Zeta23/Statement.lean from Mathlib's riemannZeta and analyticOrderAt alone:
  * IsNontrivialZero ρ  ↔  riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1
  * zeroMult ρ = (analyticOrderAt riemannZeta ρ).toNat   (the multiplicity)
  * Ncount T₁ T₂  = Σ_{ρ : IsNontrivialZero, T₁ < ρ.im ≤ T₂} zeroMult ρ   (finite sum, proved)
  * N0star T₁ T₂  = #{ρ in that window : ρ.re = 1/2}                       (distinct, on-line)
  * N0simple, Ndist, N0, Nsimple — the simple/distinct/multiplicity variants ([eq:trivialchain]).
The proof formalizes the paper "More than two thirds of the zeros of the Riemann zeta function lie
on the critical line", including proofs of all its analytic inputs:
Weil's explicit formula, the Riemann–von Mangoldt counts, the Montgomery–Vaughan weighted Hilbert
inequality, Stirling for Γ'/Γ, and the Chebyshev–Mertens prime bounds.
-/
import Zeta23.Final

namespace Zeta23

/-- **≥ 2/3 of ζ's nontrivial zeros are on the critical line** (dyadic windows (T, 2T]). -/
theorem two_thirds_on_critical_line :
    DyadicLowerBound (2 / 3) (fun T => N0star T (2 * T)) (fun T => Ncount T (2 * T)) :=
  thmA₀

/-- cumulative form: liminf_{T→∞} N₀*(T)/N(T) ≥ 2/3. -/
theorem two_thirds_on_critical_line_cumulative :
    DyadicLowerBound (2 / 3) (fun T => N0star 0 T) (fun T => Ncount 0 T) :=
  thmA₀_cumulative

end Zeta23
