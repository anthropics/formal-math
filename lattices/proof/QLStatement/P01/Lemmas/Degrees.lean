/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Lemmas.Three.Forms

/-! TRUSTED; no machine here. The words of the lemmas of Section 10 of paper 1 on degrees and slopes. -/

public section

namespace QL.HermitianLattice

open NumberField Module Matrix Real

variable {E 𝕜 ι : Type} [Field E] [NumberField E] [RCLike 𝕜] [Fintype ι] (M : HermitianLattice E ι 𝕜)

/-- Definition 10.4: `d_M(g)`, the supremum of the degrees of the saturated submodules of rank `g`. -/
@[expose] noncomputable def dSup (g : ℕ) : ℝ :=
  sSup ((fun W : M.Saturated => M.metric.degree W.1) '' {W | QL.moduleRank W.1 = g})

variable [DegreeFacts] [AllPlaces E 𝕜]

/-- Definition 10.9: the successive slope `μ_j(M) = p_M(j) - p_M(j - 1)`, `1 ≤ j ≤ rk M`. -/
@[expose] noncomputable def muAt (j : ℕ) : ℝ := M.polygon j - M.polygon (j - 1)

variable [DecidableEq ι]

/-- What (Duality) of Lemma 10.5 says of `N = M^∨` and `perp W = W^⊥`. -/
structure IsDuality (M N : HermitianLattice E ι 𝕜) (perp : M.Saturated → N.Saturated) : Prop where
  dual : M.IsDual N
  slope : N.slopeOfLattice = -M.slopeOfLattice
  isPerp : ∀ W, IsPerp W (perp W)
  bijective : perp.Bijective
  sub : ∀ W, ∃ Q, (M.quotient W).IsDual Q ∧ Q.Isometric (perp W).asLattice
  quot : ∀ W, ∃ (r : ℕ) (Q : HermitianLattice E (Fin r) 𝕜), W.asLattice.IsDualInCoords Q ∧
    (N.quotient (perp W)).Isometric Q
  muMax : N.muMax = -M.muMin

/-- `W` is a nonzero proper term of the canonical filtration. -/
@[expose] def IsProperTerm (W : M.Saturated) : Prop := (∃ t, M.IsGe t W) ∧ W ≠ ⊥ ∧ W ≠ ⊤

end QL.HermitianLattice
