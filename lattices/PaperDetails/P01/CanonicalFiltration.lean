/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import PaperDefs.P01.Hermitian
public import PaperDetails.Common.NumberFieldLattices
public import PaperDetails.Common.Slopes

/-! # Paper 1, Section 10: the canonical filtration by its semistable quotients -/

@[expose] public section

namespace QL.P01

variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [Fintype ι] [DecidableEq ι] (M : HermitianLattice E ι 𝕜)

/-- `M ≠ 0` and `μ_max(M) = μ(M)`. -/
def IsSemistable : Prop := M.carrierModule ≠ ⊥ ∧ maxSlope M = M.slopeOfLattice

/-- `0 = Y_0 ⊊ … ⊊ Y_s = M` has semistable successive quotients with strictly decreasing slopes. -/
def IsCanonicalFiltration (Y : ℕ → M.Saturated) (s : ℕ) : Prop :=
  IsFlag Y s ∧ (∀ i < s, IsSemistable (M.subquotient (Y i) (Y (i + 1)))) ∧
    ∀ i, i + 1 < s → (M.subquotient (Y (i + 1)) (Y (i + 2))).slopeOfLattice <
      (M.subquotient (Y i) (Y (i + 1))).slopeOfLattice

/-- Definition 10.9: `W` is a member of this chain, which by (Characterization) of Corollary 10.8 is the chain of the
`M^{≥ t}`. -/
def IsTerm_byQuotients (W : M.Saturated) : Prop := ∃ Y s, IsCanonicalFiltration M Y s ∧ ∃ i ≤ s, W = Y i

end QL.P01
