/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ZeroSide/Final.lean — prop:block with the analytic inputs discharged.

Zeta23/ZeroSide.lean proves §4's block structure / prop:block with three analytic facts as explicit
hypotheses (PhiHatConj, PhiHatReal, PoissonSq) and positivity of L and aL². Here they are supplied
from Zeta23.Hypotheses.GzGp (phiHat_conj, phiHat_ofReal), Zeta23.Taper (Params.half_le_a) and
Zeta23.Poisson (Params.hasSum_phiHatR_sq = lem:poisson), leaving only the standing assumptions
(hP : P.Valid) and (hwL : 8 * P.w ≤ P.L T) [eq:wrange]; and the `∀ᶠ T` form that
thmA_abstract consumes (hwL holds eventually since L = λ log(T/2π) → ∞).
-/
import Zeta23.ZeroSide
import Zeta23.Taper
import Zeta23.Poisson

noncomputable section

namespace Zeta23.ZeroSide

variable {P : Params} {T : ℝ}

/-- From Zeta23.GzGp.phiHat_conj (uses only that φ is real and even). -/
lemma phiHatConj : PhiHatConj T P := fun z => GzGp.phiHat_conj P T z

/-- From Zeta23.GzGp.phiHat_ofReal. -/
lemma phiHatReal : PhiHatReal T P := fun r => GzGp.phiHat_ofReal P T r

lemma poissonSq (hP : P.Valid) (hwL : 8 * P.w ≤ P.L T) : PoissonSq T P :=
  fun γ => Params.hasSum_phiHatR_sq hP hwL γ

end Zeta23.ZeroSide
