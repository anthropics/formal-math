/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import QL.Tactic.Small
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! # What the derivative says about a function on an interval -/

public section

open Set Filter Topology

namespace Set.OrdConnected

variable {I : Set ℝ} {f f' : ℝ → ℝ} (hI : I.OrdConnected) (h : ∀ r ∈ I, HasDerivWithinAt f (f' r) I r)
include hI h

theorem monotoneOn_of_hasDerivWithinAt (h0 : ∀ r ∈ I, 0 ≤ f' r) : MonotoneOn f I :=
  monotoneOn_of_hasDerivWithinAt_nonneg hI.convex (fun r hr => (h r hr).continuousWithinAt)
    (fun r hr => (h r (interior_subset hr)).mono interior_subset) fun r hr => h0 r (interior_subset hr)

theorem antitoneOn_of_hasDerivWithinAt (h0 : ∀ r ∈ I, f' r ≤ 0) : AntitoneOn f I := by
  simpa using (hI.monotoneOn_of_hasDerivWithinAt (fun r hr => (h r hr).neg) fun r hr => neg_nonneg.2 (h0 r hr)).neg

end Set.OrdConnected

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I : Set ℝ} {f : ℝ → E} {s t : ℝ}