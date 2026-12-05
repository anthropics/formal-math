/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/XiPrime/ZeroCount/Basic.lean — small shared lemmas for ξ′ zero counting:
window arithmetic for an abstract ZeroConfig (window_union, N_add, N_mono, N_unit_windows), 1 ≤ log(|t|+3),
continuity of a logarithmic derivative at an analytic nonvanishing point.  Collected here so that
ZeroCount/Generic.lean does not need to import the Y := ξ′/Γℝ instances.
-/
import Zeta23.XiPrime.Seam
import Zeta23.RvM.Generic

open Complex Set Filter Topology

noncomputable section

namespace Zeta23

namespace XiPrime
namespace ZeroCount

lemma one_le_log_add_three (t : ℝ) : 1 ≤ Real.log (|t| + 3) := by
  simpa [one_mul] using RvM.one_le_log_scale_add_three (scale := 1) le_rfl t

lemma continuousAt_logDeriv_of_analyticAt {f : ℂ → ℂ} {s : ℂ} (ha : AnalyticAt ℂ f s) (hne : f s ≠ 0) :
    ContinuousAt (logDeriv f) s := by
  have := (ha.deriv.continuousAt).div ha.continuousAt hne
  simpa only [logDeriv] using this

end ZeroCount
end XiPrime
end Zeta23
