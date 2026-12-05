/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/FamilyFlat.lean — the window-regularity class FamilyHyps (Zeta23/XiPrime/ExplicitFormula.lean §7)
holds for the FLAT taper family T ↦ paramsOf ϱ λ at a Gevrey profile ϱ.

FamilyHyps asks, from some T₀ on: φ_T := (Pf T).phi T is C³, tsupport φ_T ⊆ [−L/2, L/2], even, |φ_T| ≤ 1, and
‖φ_T^{(j)}‖_{L¹} ≤ C for j = 1,2,3 with C INDEPENDENT of T.  For the ramp taper φ(u) = ϱ((L/2−|u|)/w) the
derivatives live on the two ramps of width w and scale like w^{−j}, so the L¹ norms are O_w(1) uniformly in L:
Zeta23/Taper/GevreyRamps.lean proves exactly  ∫|φ^{(k)}| ≤ 2B·w·(A/w)^k·k^{sk}  for a GevreyProfile
(s, A, B) ϱ, and Zeta23/Taper/Gevrey.lean supplies the instance rhoTwo (gevreyProfile_rhoTwo).  That is all the
unconditional headline needs (Final.lean instantiates at ϱ := rhoTwo).  The generic C³-TaperProfile version
is not treated here. -/
import Zeta23.XiPrime.FamilyHyps

noncomputable section

namespace Zeta23
namespace XiPrime

/-- **FamilyHyps for the flat family at a Gevrey taper profile** (λ ∈ (0,1), w = 1). -/
theorem familyHyps_flat_gevrey {s A B : ℝ} {ϱ : ℝ → ℝ} (hϱ : Taper.GevreyProfile s A B ϱ) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam < 1) : FamilyHyps (fun _ => paramsOf ϱ lam) :=
  familyHyps_flat (paramsOf_valid hϱ.taper h0 h1.le) h1

end XiPrime
end Zeta23

end
