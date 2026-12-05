/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/ThmD/AssemblyD.lean — the parametric fixed-T core and the TracesBoundsD interface
(produced by Traces.lean/Concrete.lean, consumed by Endgame.lean).

§6 of the paper with the window-general ratio constant ([eq:ratio-general]):
  (tr G~)²/tr G~² = (λ₁ a²/(b + λ₁² J)) · N(T,2T) · (1 + O(E_T)),
replacing F(λ₁) (the flat-top case a=b→1, J→1/3).  The ONLY place Assembly.lean's fixed-T §6
endgame uses the flat top is the literal (1/λ₁ + λ₁/3) in N0star_lower_H's hfr hypothesis;
the abstract-constant copy below is proved by the same argument.
-/
import Zeta23.Assembly
import Zeta23.ThmD.Functional

noncomputable section

open Real

namespace Zeta23
namespace ThmD

/-- the window-general ratio constant of [eq:ratio-general]: c(λ₁; a, b, J) := λ₁a²/(b + λ₁²J).
Flat top (a = b = 1, J = 1/3): c = F(λ₁); Montgomery–Taylor window: c → cStar λ + O(w/L + 1/l). -/
def cRatio (lam1 a b J : ℝ) : ℝ := lam1 * a ^ 2 / (b + lam1 ^ 2 * J)

/-! ### The D-interface for the traces (produced by Traces.lean, consumed by Endgame.lean)

Mirrors Zeta23.TracesBounds (PrimeSideTemp.lean) with the window moments (a, b, J) as data and the
ratio constant cRatio(λ₁; a, b, J) in place of F(λ₁).  tr1 is [eq:tr1] verbatim (prop:trace is
window-general); ratio/frhat carry the [eq:ratio-general] main terms. -/
/-- General window-D trace bounds parametric in the density-log ratio `lam1f`
(instantiated at `P.lam1` for `ζ` as `TracesBoundsD`, and at `ThmE.lam1q P q` for `L(s, χ)`). -/
structure TracesBoundsDG (P : Params) (lam1f aT bT JT trG trG2 Ncnt : ℝ → ℝ) : Prop where
  /-- [eq:tr1] first equality (window-general prop:trace): tr G~ = a L N + O(L√X). -/
  tr1 : EvBound (fun T => trG T - aT T * P.L T * Ncnt T) (fun T => P.L T * Real.sqrt (P.X T))
  /-- [eq:ratio-general]: (tr G~)²/tr G~² = cRatio(lam1f; a, b, J) N (1 + O(E_T)). -/
  ratio : EvBound
    (fun T => trG T ^ 2 / trG2 T - cRatio (lam1f T) (aT T) (bT T) (JT T) * Ncnt T)
    (fun T => P.calE T * (cRatio (lam1f T) (aT T) (bT T) (JT T) * Ncnt T))
  /-- hat-units form consumed by the Thm-A-line endgame: the positive part of
  tr G~²/(aL)² − (1/cRatio)·N is O(E_T · (1/cRatio) N). -/
  frhat : EvBound
    (fun T => max (trG2 T / (aT T * P.L T) ^ 2
        - (cRatio (lam1f T) (aT T) (bT T) (JT T))⁻¹ * Ncnt T) 0)
    (fun T => P.calE T * ((cRatio (lam1f T) (aT T) (bT T) (JT T))⁻¹ * Ncnt T))

/-- The ζ-instance of `TracesBoundsDG` (`lam1f = P.lam1`). -/
abbrev TracesBoundsD (P : Params) (aT bT JT trG trG2 Ncnt : ℝ → ℝ) : Prop :=
  TracesBoundsDG P P.lam1 aT bT JT trG trG2 Ncnt

/-! The ε-form wrappers live in Zeta23/ThmD/Endgame.lean (abstract) and Zeta23/ThmD/Final.lean (ζ). -/

end ThmD
end Zeta23
