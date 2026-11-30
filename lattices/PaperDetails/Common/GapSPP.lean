/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices

/-! The smoothing parameter problem. -/

@[expose] public section

namespace QL.Common

open Euclid (smoothingParameter)

variable (n : ℕ) (γ : ℝ)

/-- `GapSPP_(γ,ε)`: `η_ε ≤ s` or `η_ε > γ s`, for a rational `s > 0`. -/
def GapSPP (ε : ℝ) : Search (RatMatrix n n × ℚ) fun _ => Bool := Promise.search
  ⟨fun x => HasIndependentColumns x.1 ∧ 0 < x.2 ∧ smoothingParameter ε (latticeOf x.1) ≤ x.2,
    fun x => HasIndependentColumns x.1 ∧ 0 < x.2 ∧ γ * x.2 < smoothingParameter ε (latticeOf x.1)⟩

end QL.Common
