/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Final.lean — the headline Theorem A for ζ (unconditional, dyadic and cumulative) and the
unconditional `paperInputs_zeta` package (discharging MV, Γ-facts, RvM, and Weil's explicit formula).
Multiplicity-aware Theorems B (2/3) and C (5/6) live in `Zeta23/FinalMult.lean`.
-/
import Zeta23.Main
import Zeta23.PrimeSideB.Final
import Zeta23.MV.Final
import Zeta23.GammaFacts.Complete
import Zeta23.RvM.Statement
import Zeta23.WeilEF.Main

open Filter

noncomputable section

namespace Zeta23

/-- PaperInputs from (literature EF, RvM, Γ-facts) only: cheb and MV are theorems. -/
theorem PaperInputs.of_three {Z : ZeroConfig} (hEF : EF.EF_lit Z) (hRvM : RiemannVonMangoldt Z)
    (hΓ : GammaFacts) : PaperInputs Z :=
  PaperInputs.of_lit hEF hRvM MV.mv_hilbert hΓ

/-- PaperInputs from (literature EF, RvM) only: cheb, MV and Γ are theorems. -/
theorem PaperInputs.of_two {Z : ZeroConfig} (hEF : EF.EF_lit Z) (hRvM : RiemannVonMangoldt Z) :
    PaperInputs Z :=
  PaperInputs.of_three hEF hRvM gammaFacts

/-- **H-RvM for ζ, unconditionally** (from the RvM development and the proved Γ-facts). -/
theorem riemannVonMangoldt_zeta : RiemannVonMangoldt zetaZeroConfig :=
  RvM.riemannVonMangoldt gammaFacts

/-- PaperInputs from the literature explicit formula ALONE. -/
theorem PaperInputs.of_EF (hEF : EF.EF_lit zetaZeroConfig) : PaperInputs zetaZeroConfig :=
  PaperInputs.of_two hEF riemannVonMangoldt_zeta

/-- **Weil's explicit formula for ζ**, re-exported. -/
theorem zetaEF : EF.EF_lit zetaZeroConfig := WeilEF.EF_lit_zetaZeroConfig

/-- The paper's full input package, unconditionally. -/
theorem paperInputs_zeta : PaperInputs zetaZeroConfig := PaperInputs.of_EF zetaEF

private lemma tracesStd (H : PaperInputs zetaZeroConfig) :
    ∀ lam : ℝ, 1 / 2 ≤ lam → lam < 1 → ThmTracesHyp (paramsOf stdProfile lam) zetaZeroConfig :=
  fun _ h1 h2 => PrimeSide.thm_traces (paramsOf_valid taperProfile_stdProfile (by linarith) h2.le) H

/-- **Theorem A** [thm:A], UNCONDITIONAL: for every ε > 0, for all large T, at least (2/3 − ε) of the
nontrivial zeros of Mathlib's riemannZeta with T < Im ρ ≤ 2T, counted with multiplicity, are matched
by distinct zeros on the critical line:  (2/3 − ε)·N(T,2T) ≤ N₀*(T,2T). -/
theorem thmA₀ :
    DyadicLowerBound (2 / 3) (fun T => N0star T (2 * T)) (fun T => Ncount T (2 * T)) :=
  thmA_of_traces paperInputs_zeta taperProfile_stdProfile (tracesStd paperInputs_zeta)

/-- **Theorem A**, cumulative, UNCONDITIONAL: liminf_{T→∞} N₀*(T)/N(T) ≥ 2/3. -/
theorem thmA₀_cumulative :
    DyadicLowerBound (2 / 3) (fun T => N0star 0 T) (fun T => Ncount 0 T) :=
  thmA_cumulative_of_traces paperInputs_zeta taperProfile_stdProfile (tracesStd paperInputs_zeta)

end Zeta23

end
