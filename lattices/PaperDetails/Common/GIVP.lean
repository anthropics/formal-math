/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.Common.Lattices

/-! The generalized independent vectors problem. -/

@[expose] public section

namespace QL.Common

variable (n : ℕ) (γ : ℝ)

/-- `GIVP^φ_γ`: `n` linearly independent vectors of norm at most `γ φ(L)`. -/
def GIVP (φ : ∀ {d}, Submodule ℤ (EuclideanSpace ℝ (Fin d)) → ℝ) (d := n) :
    Search (RatMatrix d n) fun _ => Fin n → RatVector d :=
  ⟨HasIndependentColumns, fun B v => AreIndependentLatticeVectors B v ∧ ∀ i, ‖toSpace (v i)‖ ≤ γ * φ (latticeOf B)⟩

end QL.Common
