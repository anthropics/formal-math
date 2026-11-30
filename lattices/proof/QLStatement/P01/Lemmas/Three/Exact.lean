/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Slopes
public import QLStatement.P01.Three.Data

/-! TRUSTED; no machine here. Elementary modifications at a prime and the determination of the canonical filtration
(paper 1, Section 24): the notions of 24.2 (`U_S` is in `Three/Data`), 24.3, 24.4 and 24.5. -/

public section

namespace QL

open NumberField Module

section
variable {E 𝕜 : Type} [Field E] [NumberField E] [RCLike 𝕜] {ι : Type} [Fintype ι] (p : Ideal (𝓞 E))

/-- The number `ϖ = (1/N) log q` for the number `q` of elements of the residue field (Section 24.2). -/
@[expose] noncomputable def varpi : ℝ := Real.log (Nat.card (𝓞 E ⧸ p)) / finrank ℚ E

namespace HermitianLattice

variable (U : HermitianLattice E ι 𝕜)

/-- The lattice `𝔭U`. -/
@[expose] def idealMul : HermitianLattice E ι 𝕜 := U.sublattice (p • U.carrierModule) Submodule.smul_le_right

/-- Definition 24.2: the image `S_W` of a saturated submodule `W` in `U/𝔭U`. -/
@[expose] def image (W : U.Saturated) : Submodule (𝓞 E ⧸ p) (U.Residue p) := Residue.image p U.carrierModule W.1

/-- The candidates of Theorem 24.5: `0`, `U` and the `U ∩ E X` for the elements `X` of the sets `𝒲^S`. -/
@[expose] def IsCandidate (𝒲 : ∀ S, Finset (U.modif p S).Saturated) (Y : U.Saturated) : Prop :=
  Y = ⊥ ∨ Y = ⊤ ∨ ∃ S, S ≠ ⊥ ∧ S ≠ ⊤ ∧ ∃ X ∈ 𝒲 S, Y = U.saturationOf X.1

/-- `(x, y)` lies on the upper boundary of the convex hull of the points `(rk Y, deg Y)`, `Y ∈ 𝒞`. -/
@[expose] def OnUpperBoundary (𝒞 : Set U.Saturated) (x y : ℝ) : Prop :=
  IsGreatest {z | (x, z) ∈ convexHull ℝ ((fun Y : U.Saturated => ((QL.moduleRank Y.1 : ℝ), U.metric.degree Y.1)) '' 𝒞)}
    y

variable [DegreeFacts] [AllPlaces E 𝕜] [DecidableEq ι]

/-- What Proposition 24.4 says of the canonical filtration `(M'_l)` of `V = W + 𝔭U`, `W = M_i`. -/
structure IsModifiedChain (M : ℕ → U.Saturated) (s i : ℕ) (V : HermitianLattice E ι 𝕜) (M' : ℕ → V.Saturated) :
    Prop where
  mod : V.carrierModule = (M i).1 ⊔ p • U.carrierModule
  metric : V.metric = U.metric
  canonical : V.IsSlopeChain M' s
  below : ∀ l ≤ i, (M' l).1 = (M l).1
  above : ∀ l ≤ s, i < l → (M' l).1 = (M i).1 ⊔ p • (M l).1
  slopes : ∀ l < s,
    (V.subquotient (M' l) (M' (l + 1))).slopeOfLattice = (U.subquotient (M l) (M (l + 1))).slopeOfLattice -
      if l < i then 0
      else varpi p

/-- What Theorem 24.5 says of the set `𝒞` of the candidates. The graph of the canonical polygon is the upper boundary
for the set of all saturated submodules; `U.polygon` gives its values at the integers. -/
structure IsDeterminedBy (𝒞 : Set U.Saturated) : Prop where
  graph : ∀ x ∈ Set.Icc (0 : ℝ) U.rank, ∃ y, U.OnUpperBoundary Set.univ x y ∧ U.OnUpperBoundary 𝒞 x y
  values : ∀ g ≤ U.rank, U.OnUpperBoundary 𝒞 g (U.polygon g)
  terms : ∀ M s, U.IsSlopeChain M s → ∀ Y, (∃ i ≤ s, Y = M i) ↔
    Y ∈ 𝒞 ∧ IsVertex U.rank U.polygon (QL.moduleRank Y.1) ∧ U.metric.degree Y.1 = U.polygon (QL.moduleRank Y.1)

end HermitianLattice

end

end QL
