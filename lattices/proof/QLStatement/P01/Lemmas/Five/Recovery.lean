/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
module

public import QLStatement.P01.Data.Groups
public import QLStatement.P01.Lemmas.Groups.ClassState
public import QLStatement.P01.Text.Five.Copy

/-! TRUSTED; no machine here. The notions of Sections 34.1 to 34.3 of paper 1. -/

public section

namespace QL.Pair

open Matrix Real
open scoped Pointwise

section
variable {ι : Type} [Fintype ι] {r : ℕ}

/-- The basis that Lemma A.1 computes from the basis `e` and the full-rank set `v`. -/
@[expose] noncomputable def shortFrom (S : Matrix ι ι ℚ) (e v : Fin r → ι → ℚ) : Fin r → ι → ℚ :=
  reducedFrom e (flagFrom e v) (sizeRed (rowsGram (gramOn S.bilin e) (flagFrom e v)))

/-- `𝒟_{L,s}` for `s² = sSq`. -/
@[expose] noncomputable def law (S : Matrix ι ι ℚ) (L : Submodule ℤ (ι → ℚ)) (sSq : ℚ) : PMF L :=
  gaussianLaw fun y : L => (quad S y : ℚ) / sSq

/-- `s_*`, where `s_*² = s² (r + 2d) / 3`. -/
noncomputable abbrev radius (r d : ℕ) (sSq : ℚ) : ℝ := √(sSq * (r + 2 * d) / 3 : ℝ)

/-- `ρ_{2/s}(L^♯ ∖ 0)` -/
@[expose] noncomputable def dualMass (S : Matrix ι ι ℚ) [DecidableEq ι] (L : Submodule ℤ (ι → ℚ)) (sSq : ℚ) : ℝ :=
  gaussianSum fun y : {y // y ∈ sharp S L ∧ y ≠ 0} => (quad S y : ℚ) * sSq / 4

/-- `Q`, where `Q² = (r + 2d) / 3`. -/
noncomputable abbrev ratio (r d : ℕ) : ℝ := √((r + 2 * d) / 3 : ℝ)

namespace Input

variable [DecidableEq ι] (D : Input ι r)

/-- `(e_i)` -/
@[expose] noncomputable def e : Fin r → ι → ℚ := shortFrom D.S D.b D.v

/-- `(e'_i)` -/
@[expose] noncomputable def e' : Fin r → ι → ℚ := shortFrom D.S (D.S.bilin.dualFamily D.b') D.v'

/-- What the circuits hold of these bases. -/
noncomputable abbrev held : Bases ι r := ⟨D.e, planes D.S D.e', forms D.S D.e⟩

/-- `M ⊆ 4 L` are lattices of rank `r`, with full-rank sets of Gram-Schmidt norms at most `R₁` and `R_M`. -/
structure Ok (R₁Sq RMSq : ℝ) : Prop where
  posDef : D.S.PosDef
  latL : D.L.IsLattice ℚ
  latM : D.M.IsLattice ℚ
  le : D.M ≤ (4 : ℤ) • D.L
  valid : D.Ω.Valid
  frame : IsFrame D.S D.L D.v R₁Sq
  frame' : IsFrame D.S (sharp D.S D.M) D.v' RMSq
  basis : IsBasis D.b D.L ℚ
  basis' : IsBasis D.b' D.M ℚ

/-- The hypotheses of Theorem 34.3, but for `ε` and the numbers of bits: (Product of norms), (Smoothing), (Samples). -/
structure Data (RM : ℝ) (d ν : ℕ) (aSq R₁Sq : ℚ) : Prop extends D.Ok R₁Sq (RM ^ 2) where
  one_le : 1 ≤ r
  RM_nonneg : 0 ≤ RM
  nine_le : 9 ≤ d
  a_pos : 0 < aSq
  modulus : 8 * √R₁Sq * RM ≤ 1
  width : 64 / 15 * log (13 * r * √(r + 2 * d)) ≤ π * aSq
  number : 8 * d * (r + 2 * d) * exp (π * aSq / 32) ≤ ν

variable (sSq : ℚ)

/-- `ϱ_i = ρ_{1/s}(ẽ'_i)` (Definition 34.4) -/
@[expose] noncomputable def rho (i : Fin r) : ℝ := exp (-π * (quad D.S (D.S.bilin.gramSchmidt D.e' i) * sSq : ℚ))

/-- `ϖ_i = s² ϱ_i` (Definition 34.4) -/
@[expose] noncomputable def varpi (i : Fin r) : ℝ := sSq * D.rho sSq i

/-- `δ = ρ_{2/s}(L^♯ ∖ 0)` (Lemma 34.5) -/
noncomputable abbrev delta : ℝ := dualMass D.S D.L sSq

/-- (Approximation), in Lemma 34.6 -/
@[expose] def Approx {ν : ℕ} (Y : Fin ν → D.L) (i : Fin r) (j : Fin ν) : Prop :=
  |1 / (ν * D.varpi sSq i) * ∑ j', sin (2 * π * (D.S.bilin (Y j') (D.S.bilin.gramSchmidt D.e' i) : ℚ)) *
    (D.S.bilin (Y j') (Y j) : ℚ) - (D.S.bilin (D.S.bilin.gramSchmidt D.e' i) (Y j) : ℚ)| < 3 / 8

/-- The assertions of Lemma 34.5, for `s² = a² R₁²`; the last four are the display (34.1). -/
structure Estimates (D : Input ι r) (d ν : ℕ) (aSq R₁Sq : ℚ) : Prop where
  two_le : 2 ≤ √(aSq : ℝ)
  exp_le : exp (-π * aSq) ≤ 1 / (24 * r)
  spans : Submodule.span ℚ {y | y ∈ D.L ∧ len D.S y ≤ radius r d (aSq * R₁Sq)} = ⊤
  le_rho (i) : exp (-π * aSq / 64) ≤ D.rho (aSq * R₁Sq) i
  le_mul_rho_sq (i) : 24 * d * ratio r d ^ 2 ≤ ν * D.rho (aSq * R₁Sq) i ^ 2
  delta_le (i) : D.delta (aSq * R₁Sq) ≤ 0.093 * D.rho (aSq * R₁Sq) i / ratio r d
  le_half (i) : 0.093 * D.rho (aSq * R₁Sq) i / ratio r d ≤ 1 / 2

end Input

end

/-- Lemma 34.6, in the situation of Theorem 34.3, for the functions `F` and `F'` of the circuit, on the coordinates in
the basis `(e_i)`. -/
@[expose] def SamplesRecovered [Sines] : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (r d ν : ℕ) (D : Input ι r) (RM : ℝ) (aSq R₁Sq : ℚ),
    D.Data RM d ν aSq R₁Sq → ∀ (Y : Fin ν → D.L) (z : Fin ν → Fin r → ℤ),
    (∀ j, (Y j : ι → ℚ) = latticePoint D.e (z j)) →
    Submodule.span ℚ (Set.range (vecs Y)) = ⊤ → (∀ j, len D.S (Y j) ≤ radius r d (aSq * R₁Sq)) →
    (∀ i j, D.Approx (aSq * R₁Sq) Y i j) →
    (backward D.S D.held (aSq * R₁Sq) (forward D.S D.Ω D.held (aSq * R₁Sq * (r + 2 * d) / 3) z)).2 = z

end QL.Pair
