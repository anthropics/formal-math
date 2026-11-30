/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDetails.P01.CanonicalFiltration

/-! # Paper 1, Section 10: the notions of Theorem 10.7 and Corollary 10.8

A linear map is given by a matrix over `E`. -/

@[expose] public section

namespace QL.P01

variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (M : HermitianLattice E ι 𝕜)

/-- `μ_min(M)`, the least slope of a nonzero quotient by a saturated submodule; `∞` for `M = 0`. -/
noncomputable def minSlope : EReal := ⨅ W : M.Saturated, ⨅ _ : W ≠ ⊤, ((M.quotient W).slopeOfLattice : EReal)

/-- `W` is `M^{≥ t}`: `μ_min(W) ≥ t` and `μ_max(M / W) < t`. -/
def IsSlopeTerm (t : ℝ) (W : M.Saturated) : Prop := t ≤ minSlope W.asLattice ∧ maxSlope (M.quotient W) < t

/-- `N` is `M^∨`, formed in coordinates `A` in which `M` has full rank. -/
def IsDualIn {r : ℕ} (A : Matrix ι (Fin r) E) (N : HermitianLattice E (Fin r) 𝕜) : Prop :=
  ∃ M' : HermitianLattice E (Fin r) 𝕜, M'.Full ∧ M'.IsIsometryOnto A M ∧ N.carrierModule = dualModule M'.carrierModule ∧
    N.metric = M'.metric.dualMetric

end QL.P01
